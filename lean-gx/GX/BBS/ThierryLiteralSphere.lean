import GX.BBS.HSPosposBothAssembly
import GX.BBS.HSAnnulusIso
import GX.BBS.HSHyphypNoTachyon
import GX.BBS.HSThierry

/-!
# A causal sphere positive in the literal reading of l.906–921, with two future hyperbolic regions

Research target `T-bbs-thierry-literal-sphere` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N67 § 6), for `bbsthm:thierry` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2175–2195) and OQ-179, which the author has answered: he means the other sign (DEC-388), so this file is no counterexample to the theorem. **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> Let $\Sigma$ be a singular causal positive HS-surface, homeomorphic to the sphere. Then, it admits at most one past hyperbolic
> component, and at most one future hyperbolic component. Moreover, we are in one of the following mutually exclusive situations (l.2176–2177)
>
> the positive case for which the parabolic
> element $g$ satisfies $gx \geq x$
> on $\tilde{L}_p$, and the negative case satisfying the reverse inequality (l.919–921)

`GX.SingularHSStructure.IsPositive` is the literal reading of l.896–921 (`g` the factor of the holonomy of a developing pair); `GX.SingularHSStructure.IsPositiveGlue` is the convention of record (DEC-232, DEC-250 (b)). The two are opposite at the light-like points used here.

## Main declarations

`S̄₂` is `GX.PosposBothComplete.Sbar D hζ` with `GX.PosposBothAssembly.Assembled D hζ λ Ψ`; `T₁`, `T₂` (`dsReg Ψ i`) its de Sitter regions, `circOf Ψ i b` the circle of photons of sign `b` beside `T_i`; `Σ_θ` the suspension of a circle of cone angle `θ` over a point of `ℍ²₊`.

* **The result.** `IsLiteralSphere B θ`: `B` is a closed connected causal singular HS-surface homeomorphic to `Sph2`, `IsPositive` and not `IsPositiveGlue`, with one past hyperbolic region, an open annulus, **two future ones**, open discs, each with a point of cone angle `θ`, two de Sitter regions, open annuli, and no singular point in `dS²(Σ)`. `exists_isLiteralSphere`: one exists for `ζ > 0` and `−coth(ζ/4) < λ < −tanh(ζ/4)`, with `θ = coneθ ζ λ = 2 arccos(cosh(ζ/2) + λ sinh(ζ/2)) ∈ ]0, 2π[`; `exists_isLiteralSphere_angle`: for every `θ ∈ ]0, 2π[`.
* **The theorem in this reading.** For such a surface: `IsLiteralSphere.two_future`, `(B.hypRegions true).ncard = 2`, so not `AtMostOneHypRegion`; `IsLiteralSphere.no_situation`, none of the four situations, for `GX.HyphypRegular.discSituation`, `GX.Thierry.printedSituation`, `GX.Thierry.inclusiveSituation`; `IsLiteralSphere.no_btz`, no BTZ-like point, `sTwo B = ∅`. `literal_reading_fails`: « causal, `IsPositive`, homeomorphic to the sphere » implies neither the first sentence nor the list.
* **(A) The holonomy.** `holonomy_conj`: a map of the strip onto the surgered region that reads the points `pt` and has the powers of `f` as fibres has `f` conjugate to `holG ζ λ = B̃ P̃⁻¹`. `hasSideHolonomy_dsReg`: `holG ζ λ` is a holonomy of the four circles of `S̄₂`, read from the side of `T_i`, for `λ < −tanh(ζ/4)`. `isEllipticOfAngle_dsReg`: in the window they are `GX.AnnulusIso.IsEllipticOfAngle` of angle `coneθ ζ λ`.
* **(B)** `exists_iso_model`: `closure T_i ≃ₜ closure T'`, `T'` the de Sitter region of `Σ_θ`, `GX.AnnulusIso.IsAnnulusIso`, past circle to past circle.
* **(C) The gluing**, general: `twoCopies`, two disjoint copies of a surface; `exists_glue`, `exists_capped`, `IsCapped`. The open set `M ∖ closure Hp` and two copies of `N ∖ closure Hm'` are glued along `T_i ≅ T'`. `RingPicture`: the picture of a surface with one hyperbolic region of each sign; `CapData.exists_capped`: the glued surface exists and is Hausdorff; `Capped.compactSpace`, `Capped.connectedSpace`.
* **(D)** `Capped.regions`, `Capped.isSingularHSSurface`, `Capped.isCausal`, `Capped.isPositive`.
* **(E) The sphere.** `sphere_of_three`: an annulus and two discs attached along its ends. `Capped.sphere`: the glued surface is a sphere if `closure Hm` is a closed annulus. `exists_annulus`: it is one for `S̄₂`, the light-like points included.
* **Instance** `exists_isLiteralSphere_one`: `ζ = 1`, `λ = −1`, `θ = 2 arccos(e^{−1/2})`.

## The proof

*(A)* On the strip `x − 1 < y < x` the band `0 < F < 2ζ` of the torus and the strip about the cut leaf are two maps `alpha`, `beta` that read `pt`; they agree above the cut leaf, and `beta w = alpha (B̃ P̃⁻¹ w)` below. Two maps that read `pt` and agree near a point agree on a connected open set. *(C)* A sequence of `T_i` that tends to the past circle in `S̄₂` tends to the past circle in `Σ_θ`, which is removed there: so the space is Hausdorff. *(D)* A closed causal curve stays in one `T_i`, which is a region of `S̄₂`, causal in the window. The singular points left are `x̄₁`, `x̄₂`, of the sign of `λ < 0`, and two points of cone angle `θ < 2π`. *(E)* `closure ℍ²₋(S̄₂)` is the closed annulus `{(f, v)}` of the torus; at the two points replaced by `x̄₁`, `x̄₂` a cluster value cannot be a point of the torus.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| « singular causal […] HS-surface, homeomorphic to the sphere » (l.2176), closed and connected (l.1862) | ✓ `IsClosedCausalHSSurface`, `Nonempty (X ≃ₜ Sph2)` |
| « positive » | ✓ `IsPositive`, the literal reading; `¬ IsPositiveGlue` |
| `sTwo A = ∅` | ✓ `IsLiteralSphere.no_btz` |
| two future regions; one past annulus; two de Sitter annuli | ✓ `IsLiteralSphere` |
| « none of the four situations » | ✓ `no_situation`, three forms of the list |
| `−coth(ζ/4) < λ < −tanh(ζ/4)` | ✓ carried, `coth` written `(tanh (ζ/4))⁻¹` |
| instance `ζ = 1`, `λ = −1` | ✓ |

## SCOPE (disclosed)

* **(a) What this is not.** The statement of `bbsthm:thierry` is refuted here in one reading of « positive » only; the author means the other one (OQ-179, DEC-388). In the convention of record the printed conclusion is proved, `GX.Thierry.thierry_printed` (`GX.BBS.HSThierryFull`, not imported here), under its hypotheses, and the surfaces of this file are not positive there.
* **(b)** « Oriented » (l.949) is not a clause of `IsSingularHSSurface`, nor of `IsLiteralSphere`; the orientation is the one that the HS-structure induces off the singular set (DEC-225 (a)). That there is one is argued, not formalized: the chart changes are in `SO₀(1,2)`, which preserves an orientation of `HS²`.
* **(c)** A causal curve stays off the singular set by the library's definition (`GX.BBS.HSCausal` SCOPE (a)).
* **(d)** Nothing is said of `bbsprop:hyphyp`, nor of the uniqueness of these spheres.
* **(e) What is used of the sign.** The light-like clause (l.917–921), at two points of degree `2`, and `θ < 2π`; there is no space-like singularity, so l.906–915 is not used.
* **(f) The four situations** are the predicates of the library, with the readings of DEC-293 and DEC-328. The counts alone, one past hyperbolic region, two future ones and two de Sitter regions (`IsLiteralSphere`), exclude the four printed sentences.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; the strict `GX.BBS.HSPosposBothAssembly`, `GX.BBS.HSAnnulusIso`, `GX.BBS.HSThierry` and what they import; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX.LiteralSphere

/-! ## 1. Two maps of the strip that read the points `pt` -/

section PartA

open GX.AnnulusNormalForm (strip closedStrip labelPt futPt)
open GX.ConeRecutCircle (lor lor_mul lor_inv lor_surjective)

section Compare

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {b : Bool} {S : Set (ℝ × ℝ)} {φ ψ : ℝ × ℝ → M}

/-- `g ∈ G̃` on the plane of labels. -/
def act (g : GTilde) (w : ℝ × ℝ) : ℝ × ℝ := (g w.1, g w.2)

theorem act_mul (g h : GTilde) (w : ℝ × ℝ) : act (g * h) w = act g (act h w) := rfl

theorem act_one (w : ℝ × ℝ) : act 1 w = w := rfl

theorem act_inv_act (g : GTilde) (w : ℝ × ℝ) : act g⁻¹ (act g w) = w := by rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (g : GTilde) (w : ℝ × ℝ) : act g (act g⁻¹ w) = w := by rw [← act_mul, mul_inv_cancel, act_one]

theorem continuous_act (g : GTilde) : Continuous (act g) :=
  ((GTilde.continuous g).comp continuous_fst).prodMk ((GTilde.continuous g).comp continuous_snd)

theorem act_mem_strip {g : GTilde} {w : ℝ × ℝ} (hw : w ∈ strip) : act g w ∈ strip :=
  (AnnulusNormalForm.apply_mem_strip g).1 hw

theorem labelPt_act (b : Bool) (g : GTilde) {w : ℝ × ℝ} (hw : w ∈ strip) : labelPt b (act g w) = lor g • labelPt b w :=
  AnnulusNormalForm.labelPt_apply b g (AnnulusNormalForm.strip_subset hw)

/-- **`φ` reads the points `pt(x, y)` on `S`**: near every `w ∈ S`, every chart at `φ w` reads `φ` as `G • pt`, `G ∈ SO₀(1,2)`. -/
def ReadsOn (A : SingularHSStructure M) (b : Bool) (S : Set (ℝ × ℝ)) (φ : ℝ × ℝ → M) : Prop :=
  ∀ w ∈ S, ∀ e ∈ A.atlas, φ w ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝 w, e (φ w') = G • labelPt b w'

theorem eq_of_eventually_labelPt {w : ℝ × ℝ} (hw : w ∈ strip) {G G' : Causal.Flat.lorentz 2}
    (h : ∀ᶠ w' in 𝓝 w, G • labelPt b w' = G' • labelPt b w') : G = G' := by
  refine AnnulusNormalForm.eq_of_eventually_futPt hw (h.mono fun w' h' => ?_)
  cases b
  · have : G • (-(futPt w')) = G' • (-(futPt w')) := h'
    rw [hs_smul_neg, hs_smul_neg] at this
    exact neg_injective this
  · exact h'

/-- Two points of the strip with one point `pt` differ by a power of `δ`. -/
theorem exists_delta_of_labelPt_eq {w w' : ℝ × ℝ} (hw : w ∈ strip) (hw' : w' ∈ strip) (h : labelPt b w = labelPt b w') :
    ∃ n : ℤ, w' = act (GTilde.delta ^ n) w := by
  obtain ⟨-, h1, h2⟩ := AnnulusNormalForm.labelPt_spec b hw
  obtain ⟨-, h1', h2'⟩ := AnnulusNormalForm.labelPt_spec b hw'
  rw [← h, h1] at h1'
  rw [← h, h2] at h2'
  obtain ⟨n, hn⟩ := bdAngle_eq_bdAngle_iff.1 (Subtype.ext h1')
  obtain ⟨m, hm⟩ := bdAngle_eq_bdAngle_iff.1 (Subtype.ext h2')
  have hnm : n = m := by
    have a1 := hw.1; have a2 := hw.2; have a3 := hw'.1; have a4 := hw'.2
    rw [hn, hm] at a1 a2
    have b1 : (n : ℝ) < m + 1 := by linarith
    have b2 : (m : ℝ) < n + 1 := by linarith
    have c1 : n < m + 1 := by exact_mod_cast b1
    have c2 : m < n + 1 := by exact_mod_cast b2
    omega
  subst hnm
  refine ⟨-n, Prod.ext ?_ ?_⟩ <;> simp only [act, GTilde.delta_zpow_apply] <;> push_cast <;> linarith

theorem lor_delta_zpow (n : ℤ) : lor (GTilde.delta ^ n) = 1 := by
  rw [lor, map_zpow, GTilde.toPSL_delta, one_zpow, map_one]

/-- **A local symmetry of a reading map that fixes a point is the identity.** -/
theorem eq_one_of_local {w : ℝ × ℝ} (hw : w ∈ strip) {h : GTilde} (hh : act h w = w) (hr : ReadsOn A b strip φ) (hs : φ w ∉ A.sing)
    (he : ∀ᶠ w' in 𝓝 w, φ (act h w') = φ w') : h = 1 := by
  obtain ⟨e, he', hwe⟩ := A.exists_chart hs
  obtain ⟨G, hG⟩ := hr w hw e he' hwe
  have h1 : Tendsto (act h) (𝓝 w) (𝓝 w) := by have := (continuous_act h).tendsto w; rwa [hh] at this
  have h2 : G * lor h = G := by
    refine eq_of_eventually_labelPt (b := b) hw ?_
    filter_upwards [hG, h1.eventually hG, he, AnnulusNormalForm.isOpen_strip.mem_nhds hw] with w' a1 a2 a3 a4
    rw [mul_smul, ← labelPt_act b h a4, ← a2, a3, a1]
  have h3 : lor h = 1 := by simpa using h2
  obtain ⟨n, hn⟩ := exists_delta_of_labelPt_eq (b := b) (w := w) (w' := w) hw hw rfl
  have h4 : GTilde.toPSL h = 1 := by
    have : pslEquivLorentz (GTilde.toPSL h) = pslEquivLorentz 1 := by rw [map_one]; exact h3
    exact pslEquivLorentz.injective this
  have h5 : h ∈ GTilde.toPSL.ker := h4
  rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at h5
  obtain ⟨m, rfl⟩ := h5
  have h6 := congrArg Prod.fst hh
  simp only [act, GTilde.delta_zpow_apply] at h6
  have : m = 0 := by
    have : (m : ℝ) = 0 := by linarith
    exact_mod_cast this
  rw [this, zpow_zero]

/-- **Two reading maps that agree near one point agree on a connected open set.** -/
theorem eqOn_of_reads [T2Space M] (hS : IsOpen S) (hSc : IsPreconnected S) (hSs : S ⊆ strip) (hns : ∀ w ∈ S, φ w ∉ A.sing)
    (hφc : ContinuousOn φ S) (hψc : ContinuousOn ψ S) (hφ : ReadsOn A b S φ) (hψ : ReadsOn A b S ψ) {w₀ : ℝ × ℝ} (hw₀ : w₀ ∈ S)
    (h : φ =ᶠ[𝓝 w₀] ψ) : EqOn φ ψ S := by
  have key : S ⊆ {w | φ =ᶠ[𝓝 w] ψ} := by
    refine hSc.subset_of_closure_inter_subset isOpen_setOf_eventually_nhds ⟨w₀, hw₀, h⟩ ?_
    rintro w ⟨hwc, hw⟩
    have hφw := hφc.continuousAt (hS.mem_nhds hw)
    have hψw := hψc.continuousAt (hS.mem_nhds hw)
    have hf : ∃ᶠ w' in 𝓝 w, φ =ᶠ[𝓝 w'] ψ := mem_closure_iff_frequently.1 hwc
    have he : φ w = ψ w := by
      by_contra hne
      obtain ⟨U, V, hU, hV, hwU, hwV, hd⟩ := t2_separation hne
      obtain ⟨w', h1, h2, h3⟩ := (hf.and_eventually ((hφw.eventually (hU.mem_nhds hwU)).and (hψw.eventually (hV.mem_nhds hwV)))).exists
      rw [h1.self_of_nhds] at h2
      exact disjoint_left.1 hd h2 h3
    obtain ⟨e, he', hwe⟩ := A.exists_chart (hns w hw)
    obtain ⟨G, hG⟩ := hφ w hw e he' hwe
    obtain ⟨G', hG'⟩ := hψ w hw e he' (he ▸ hwe)
    obtain ⟨w', h1, h2, h3, h4⟩ := (hf.and_eventually ((eventually_eventually_nhds.2 hG).and ((eventually_eventually_nhds.2 hG').and (hS.mem_nhds hw)))).exists
    have hGG : G = G' := eq_of_eventually_labelPt (b := b) (hSs h4) (by
      filter_upwards [h1, h2, h3] with u a1 a2 a3
      rw [← a2, a1, a3])
    subst hGG
    filter_upwards [hG, hG', hφw.preimage_mem_nhds (e.open_source.mem_nhds hwe), hψw.preimage_mem_nhds (e.open_source.mem_nhds (he ▸ hwe))] with u a1 a2 a3 a4
    exact e.injOn a3 a4 (by rw [a1, a2])
  exact fun w hw => (key hw).self_of_nhds

/-- **Two reading maps with a common value agree near it, up to one `g ∈ G̃`.** -/
theorem exists_match {w w' : ℝ × ℝ} (hw : w ∈ strip) (hw' : w' ∈ strip) (he : φ w = ψ w') (hns : φ w ∉ A.sing) (hφc : ContinuousAt φ w)
    (hψc : ContinuousAt ψ w') (hφ : ReadsOn A b {w} φ) (hψ : ReadsOn A b {w'} ψ) :
    ∃ g : GTilde, act g w = w' ∧ ∀ᶠ u in 𝓝 w', φ (act g⁻¹ u) = ψ u := by
  obtain ⟨e, he', hwe⟩ := A.exists_chart hns
  obtain ⟨G, hG⟩ := hφ w rfl e he' hwe
  obtain ⟨G', hG'⟩ := hψ w' rfl e he' (he ▸ hwe)
  obtain ⟨g₁, hg₁⟩ := lor_surjective (G'⁻¹ * G)
  have h1 : labelPt b (act g₁ w) = labelPt b w' := by
    rw [labelPt_act b g₁ hw, hg₁, mul_smul, ← hG.self_of_nhds, he, hG'.self_of_nhds, inv_smul_smul]
  obtain ⟨n, hn⟩ := exists_delta_of_labelPt_eq (act_mem_strip hw) hw' h1
  set g := GTilde.delta ^ n * g₁ with hg
  have hgw : act g w = w' := by rw [hg, act_mul, ← hn]
  have hlg : lor g = G'⁻¹ * G := by rw [hg, lor_mul, lor_delta_zpow, one_mul, hg₁]
  have hgi : act g⁻¹ w' = w := by rw [← hgw, act_inv_act]
  have ht : Tendsto (act g⁻¹) (𝓝 w') (𝓝 w) := by have := (continuous_act g⁻¹).tendsto w'; rwa [hgi] at this
  refine ⟨g, hgw, ?_⟩
  filter_upwards [ht.eventually hG, hG', (hφc.tendsto.comp ht) (e.open_source.mem_nhds hwe),
    hψc.preimage_mem_nhds (e.open_source.mem_nhds (he ▸ hwe)), AnnulusNormalForm.isOpen_strip.mem_nhds hw'] with u a1 a2 a3 a4 a5
  refine e.injOn a3 a4 ?_
  show e (φ (act g⁻¹ u)) = e (ψ u)
  rw [a1, a2, labelPt_act b _ a5, lor_inv, hlg, ← mul_smul]
  congr 1
  group

theorem ReadsOn.act (h : ReadsOn A b strip φ) (g : GTilde) : ReadsOn A b strip (φ ∘ act g) := by
  intro w hw e he hwe
  obtain ⟨G, hG⟩ := h _ (act_mem_strip hw) e he hwe
  refine ⟨G * lor g, ?_⟩
  filter_upwards [(continuous_act g).continuousAt.eventually hG, AnnulusNormalForm.isOpen_strip.mem_nhds hw] with u a1 a2
  rw [Function.comp_apply, a1, labelPt_act b g a2, mul_smul]

theorem ReadsOn.mono {S' : Set (ℝ × ℝ)} (h : ReadsOn A b S φ) (hS : S' ⊆ S) : ReadsOn A b S' φ := fun w hw => h w (hS hw)

end Compare

end PartA

/-! ## 2. The surgered region is the strip modulo `B̃ P̃⁻¹` -/

section PartB

open GX.AnnulusNormalForm (strip closedStrip labelPt futPt)
open GX.ConeRecutCircle (lor lor_mul lor_inv lor_surjective)

section Surgered

open PosposGlue hiding strip
open PosposLeaf PosposCausal

/-- `B̃`, the lift of the boost `B_ζ` that fixes the ends `±1/4` of the arc. -/
def bG (ζ : ℝ) : GTilde := GTilde.ofLift (bL_spec ζ).1

/-- `P̃`, the lift of the parabolic `P_λ` that fixes `0`. -/
def pG (l : ℝ) : GTilde := GTilde.ofLift (pL_spec l).1

/-- **`G̃ = B̃ P̃⁻¹`**, the holonomy of the surgered region. -/
def holG (ζ l : ℝ) : GTilde := bG ζ * (pG l)⁻¹

theorem bG_apply (ζ t : ℝ) : bG ζ t = bL ζ t := rfl

theorem pG_apply (l t : ℝ) : pG l t = pL l t := rfl

theorem lor_bG (ζ : ℝ) : lor (bG ζ) = HS.boost (1 : Fin 2) ζ := by
  rw [← spinLorentz_boostSL1, lor, bG, GTilde.toPSL_ofLift]; rfl

theorem lor_pG (l : ℝ) : lor (pG l) = PosposGlue.parab l := by
  rw [lor, pG, GTilde.toPSL_ofLift]; rfl

theorem pG_zero (l : ℝ) : pG l 0 = 0 := (pL_spec l).2

theorem pG_inv_zero (l : ℝ) : (pG l)⁻¹ 0 = 0 := by
  have := GTilde.inv_apply_apply (pG l) 0
  rwa [pG_zero] at this

theorem holG_zero (ζ l : ℝ) : holG ζ l 0 = bL ζ 0 := by
  rw [holG, GTilde.coe_mul_apply, pG_inv_zero]; rfl

theorem bL_zero_mem {ζ : ℝ} (hζ : 0 < ζ) : bL ζ 0 ∈ Ioo (0 : ℝ) (1 / 4) := by
  refine ⟨?_, (bL_mem_Win ζ ⟨by norm_num, by norm_num⟩).2⟩
  obtain ⟨s, -, hs0, -, hs⟩ := exists_s hζ
  have := (bL_spec ζ).1.strictMono hs0
  rwa [hs] at this

/-- **`pt(x, y)`, `y` in the window**: in `dS²`, over the arc, with `F = angF y`. -/
theorem win_spec {w : ℝ × ℝ} (hw : w ∈ strip) (hW : w.2 ∈ Win) :
    labelPt true w ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX (labelPt true w) ∧ hsTorusF (labelPt true w) = angF w.2 := by
  obtain ⟨h0, -, h2⟩ := AnnulusNormalForm.labelPt_spec true hw
  have hc := mem_closedDS_of_mem_deSitter h0
  have h3 : isoField (-1) (labelPt true w) = (bdAngle w.2 : HS 2) := by
    have : -AnnulusNormalForm.leafSign true = -1 := by simp [AnnulusNormalForm.leafSign]
    rwa [this] at h2
  have hl : lab (labelPt true w) = RP1.proj w.2 := by
    apply rp1ToBdPlus.injective
    rw [rp1ToBdPlus_lab hc]
    apply Subtype.ext
    have h4 := coe_isoField_eq_iota neg_one_sq ⟨_, hc⟩
    rw [iota_congr (neg_neg 1) _ (one_pow 2)] at h4
    exact h4.symm.trans h3
  exact ⟨h0, window_of_lab hc hl hW⟩

theorem angF_zero : angF 0 = 0 := by simp [angF, kLog]

variable {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ)

theorem angF_bL_zero : angF (bL ζ 0) = 2 * ζ := by
  have hw : ((1 / 2 : ℝ), (0 : ℝ)) ∈ strip := by constructor <;> norm_num
  have h0 : (0 : ℝ) ∈ Win := ⟨by norm_num, by norm_num⟩
  obtain ⟨h1, h2, h3⟩ := win_spec hw h0
  have hs : act (bG ζ) (1 / 2, 0) ∈ strip := act_mem_strip hw
  obtain ⟨-, -, h4⟩ := win_spec hs (bL_mem_Win ζ h0)
  rw [labelPt_act true _ hw, lor_bG, hsTorusF_boost ζ
    ((mem_hsTorusOmega_iff_of_mem_closedDS (mem_closedDS_of_mem_deSitter h1)).2 h2.ne'), h3, angF_zero, zero_add] at h4
  exact h4.symm

/-- The fundamental part of the strip, over the band `0 < F < 2ζ`. -/
def dom (ζ : ℝ) : Set (ℝ × ℝ) := {w | w ∈ strip ∧ w.2 ∈ Ioo 0 (bL ζ 0)}

theorem isOpen_dom : IsOpen (dom ζ) := AnnulusNormalForm.isOpen_strip.inter (isOpen_Ioo.preimage continuous_snd)

theorem dom_subset : dom ζ ⊆ strip := fun _ h => h.1

theorem isPreconnected_dom : IsPreconnected (dom ζ) :=
  (AnnulusNormalForm.convex_strip.inter ((convex_Ioo 0 (bL ζ 0)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))).isPreconnected

include hζ in
theorem dom_win {w : ℝ × ℝ} (hw : w ∈ dom ζ) : w.2 ∈ Win := ⟨by linarith [hw.2.1], hw.2.2.trans (bL_zero_mem hζ).2⟩

include hζ in
theorem dom_inBand {w : ℝ × ℝ} (hw : w ∈ dom ζ) : InBand ζ baseU (labelPt true w) := by
  have hW := dom_win hζ hw
  obtain ⟨h1, h2, h3⟩ := win_spec hw.1 hW
  have h0 : (0 : ℝ) ∈ Win := ⟨by norm_num, by norm_num⟩
  refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS (mem_closedDS_of_mem_deSitter h1)).2 h2.ne', ?_, ?_⟩ <;> rw [hsTorusF_baseU, h3]
  · rw [← angF_zero]; exact strictMonoOn_angF h0 hW hw.2.1
  · rw [zero_add, ← angF_bL_zero]; exact strictMonoOn_angF hW (bL_mem_Win ζ h0) hw.2.2

open Classical in
/-- The band, read on the labels: `w ↦ ι₁ (π (pt w))`. -/
def alpha (w : ℝ × ℝ) : Sp hζ l :=
  if h : InBand ζ baseU (labelPt true w) then bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h) else (region_nonempty hζ l).some

open Classical in
/-- The strip about the cut leaf, read on the labels: `w ↦ ι₂ (P⁻¹ pt w) = ι₂ (pt (P̃⁻¹ w))`. -/
def beta (w : ℝ × ℝ) : Sp hζ l :=
  if h : labelPt true (act (pG l)⁻¹ w) ∈ V hζ hsTorusX_baseU (parab_smul_baseU l) then i₂ hζ l ⟨_, h⟩ else (region_nonempty hζ l).some

theorem alpha_eq {w : ℝ × ℝ} (h : InBand ζ baseU (labelPt true w)) :
    alpha hζ l w = bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h) := dif_pos h

theorem beta_eq {w : ℝ × ℝ} (h : labelPt true (act (pG l)⁻¹ w) ∈ V hζ hsTorusX_baseU (parab_smul_baseU l)) :
    beta hζ l w = i₂ hζ l ⟨_, h⟩ := dif_pos h

theorem isOpen_inBand : IsOpen {w : ℝ × ℝ | InBand ζ baseU (labelPt true w)} := by
  have h1 : IsOpen ((hsTorusOmega : Set (HS 2)) ∩ hsTorusF ⁻¹' Ioo (hsTorusF (baseU : HS 2)) (hsTorusF (baseU : HS 2) + 2 * ζ)) :=
    continuousOn_hsTorusF.isOpen_inter_preimage hsTorusOmega.isOpen isOpen_Ioo
  exact h1.preimage (AnnulusNormalForm.continuous_labelPt true)

/-- `w ↦ pt w` with values in the band. -/
theorem continuous_bandPt : Continuous fun w : {w : ℝ × ℝ | InBand ζ baseU (labelPt true w)} => bandPt w.2 :=
  Continuous.subtype_mk (Continuous.subtype_mk ((AnnulusNormalForm.continuous_labelPt true).comp continuous_subtype_val) _) _

theorem continuousOn_alpha : ContinuousOn (alpha hζ l) {w | InBand ζ baseU (labelPt true w)} := by
  rw [continuousOn_iff_continuous_restrict]
  have hb : Continuous (bandMap hζ hsTorusX_baseU (parab_smul_baseU l)) := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨ψ, hz, he, -⟩ := exists_isIso_bandMap hζ hsTorusX_baseU (parab_smul_baseU l) z
    rw [← he]; exact ψ.continuousAt hz
  exact (hb.comp continuous_bandPt).congr fun w => (alpha_eq hζ l w.2).symm

theorem reads_alpha : ReadsOn (Surf hζ l) true {w | InBand ζ baseU (labelPt true w)} (alpha hζ l) := by
  intro w hw e he hwe
  let z : {w : ℝ × ℝ | InBand ζ baseU (labelPt true w)} → U₁ hζ := fun w => ⟨(bandPt w.2 : HSTorus ζ), orbitMk_notMem_K_of_band hζ (bandPt w.2).2⟩
  have hz : Continuous z := Continuous.subtype_mk (continuous_subtype_val.comp continuous_bandPt) _
  rw [alpha_eq hζ l hw] at hwe
  obtain ⟨ψ, -, hψ, g, hg⟩ := chart_rel_torus hζ l he (z ⟨w, hw⟩) hwe
  refine ⟨g, ?_⟩
  have h1 := hz.continuousAt.eventually hg
  rw [← (isOpen_inBand (ζ := ζ)).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨w, hw⟩, eventually_map]
  refine h1.mono fun w' h2 => ?_
  rw [hψ] at h2
  show e (alpha hζ l w') = g • labelPt true w'
  rw [alpha_eq hζ l w'.2]
  exact h2

/-- The labels over the strip about the cut leaf. -/
def leafDom : Set (ℝ × ℝ) := {w | labelPt true (act (pG l)⁻¹ w) ∈ V hζ hsTorusX_baseU (parab_smul_baseU l)}

theorem isOpen_leafDom : IsOpen (leafDom hζ l) :=
  (V hζ hsTorusX_baseU (parab_smul_baseU l)).isOpen.preimage ((AnnulusNormalForm.continuous_labelPt true).comp (continuous_act _))

/-- The point of the strip `V` with the labels `P̃⁻¹ w`. -/
def leafPt (w : leafDom hζ l) : V hζ hsTorusX_baseU (parab_smul_baseU l) := ⟨labelPt true (act (pG l)⁻¹ w), w.2⟩

theorem continuous_leafPt : Continuous (leafPt hζ l) :=
  Continuous.subtype_mk (((AnnulusNormalForm.continuous_labelPt true).comp (continuous_act _)).comp continuous_subtype_val) _

theorem beta_eq' (w : leafDom hζ l) : beta hζ l w = i₂ hζ l (leafPt hζ l w) := beta_eq hζ l w.2

theorem continuousOn_beta : ContinuousOn (beta hζ l) (leafDom hζ l) := by
  rw [continuousOn_iff_continuous_restrict]
  exact ((isOpenEmbedding_i₂ hζ l).continuous.comp (continuous_leafPt hζ l)).congr fun w => (beta_eq' hζ l w).symm

theorem reads_beta : ReadsOn (Surf hζ l) true (leafDom hζ l ∩ strip) (beta hζ l) := by
  rintro w ⟨hw, hws⟩ e he hwe
  rw [beta_eq' hζ l ⟨w, hw⟩] at hwe
  obtain ⟨g, hg⟩ := chart_rel_strip hζ l he _ hwe
  refine ⟨g * lor (pG l)⁻¹, ?_⟩
  have h2 : ∀ᶠ w' : leafDom hζ l in 𝓝 ⟨w, hw⟩, e (beta hζ l w') = g • labelPt true (act (pG l)⁻¹ w') := by
    refine ((continuous_leafPt hζ l).continuousAt.eventually hg).mono fun w' h3 => ?_
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h3
    rw [beta_eq' hζ l w']
    exact h3
  have h4 : ∀ᶠ w' in 𝓝 w, e (beta hζ l w') = g • labelPt true (act (pG l)⁻¹ w') := by
    rw [← (isOpen_leafDom hζ l).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨w, hw⟩, eventually_map]
    exact h2
  filter_upwards [h4, AnnulusNormalForm.isOpen_strip.mem_nhds hws] with w' h3 h5
  rw [h3, mul_smul, labelPt_act true _ h5]

/-- **Above the cut leaf** (`y > 0`) the two readings agree: the strip is glued by `P_λ`. -/
theorem beta_eq_alpha {w : ℝ × ℝ} (hw : w ∈ leafDom hζ l) (hd : w ∈ dom ζ) (hW : (pG l)⁻¹ w.2 ∈ Win) : beta hζ l w = alpha hζ l w := by
  have hs : act (pG l)⁻¹ w ∈ strip := act_mem_strip hd.1
  have hpos : 0 < (pG l)⁻¹ w.2 := by rw [← pG_inv_zero l]; exact GTilde.strictMono _ hd.2.1
  obtain ⟨-, -, h3⟩ := win_spec hs hW
  have hF : hsTorusF (baseU : HS 2) < hsTorusF (labelPt true (act (pG l)⁻¹ w)) := by
    rw [h3, hsTorusF_baseU, ← angF_zero]
    exact strictMonoOn_angF ⟨by norm_num, by norm_num⟩ hW hpos
  have hV : labelPt true (act (pG l)⁻¹ w) ∈ VPlus ζ baseU (PosposGlue.parab l) := by
    rcases hw with (h | h) | h
    · exact absurd h.2.2.2 (not_lt.2 hF.le)
    · exact absurd ((mem_leaf_iff hsTorusX_baseU).1 h).2.2 hF.ne'
    · exact h
  have hP : PosposGlue.parab l • labelPt true (act (pG l)⁻¹ w) = labelPt true w := by
    rw [← lor_pG, ← labelPt_act true _ hs, act_act_inv]
  rw [beta_eq hζ l hw, alpha_eq hζ l (dom_inBand hζ hd)]
  refine (ι₂_eq_ι₁_of_VPlus hζ hsTorusX_baseU (parab_smul_baseU l) hV).trans ?_
  refine congrArg (i₁ hζ l) (Subtype.ext ?_)
  exact congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext hP)

/-- **Below the cut leaf** (`y < 0`) `β(w) = α(G̃ w)`: the other side of the strip is glued by the identity, and `B_ζ` is in the lattice. -/
theorem beta_eq_alpha_holG {w : ℝ × ℝ} (hw : w ∈ leafDom hζ l) (hs' : w ∈ strip) (hd : act (holG ζ l) w ∈ dom ζ) (hW : (pG l)⁻¹ w.2 ∈ Win) (hneg : w.2 < 0) :
    beta hζ l w = alpha hζ l (act (holG ζ l) w) := by
  have hs : act (pG l)⁻¹ w ∈ strip := act_mem_strip hs'
  have hlt : (pG l)⁻¹ w.2 < 0 := by
    have := GTilde.strictMono (pG l)⁻¹ hneg
    rwa [pG_inv_zero] at this
  obtain ⟨h1, h2, h3⟩ := win_spec hs hW
  have hF : hsTorusF (labelPt true (act (pG l)⁻¹ w)) < hsTorusF (baseU : HS 2) := by
    rw [h3, hsTorusF_baseU, ← angF_zero]
    exact strictMonoOn_angF hW ⟨by norm_num, by norm_num⟩ hlt
  have hV : labelPt true (act (pG l)⁻¹ w) ∈ VMinus ζ baseU := by
    rcases hw with (h | h) | h
    · exact h
    · exact absurd ((mem_leaf_iff hsTorusX_baseU).1 h).2.2 hF.ne
    · exact absurd h.1.2.2.1 (not_lt.2 hF.le)
  have hP : HS.boost (1 : Fin 2) ζ • labelPt true (act (pG l)⁻¹ w) = labelPt true (act (holG ζ l) w) := by
    rw [← lor_bG, ← labelPt_act true _ hs, holG, act_mul]
  rw [beta_eq hζ l hw, alpha_eq hζ l (dom_inBand hζ hd)]
  have hj := Causal.Gluing.ι₁_j₁ (j₁ := j₁ hζ hsTorusX_baseU (P := PosposGlue.parab l)) (j₂ := j₂ hζ hsTorusX_baseU (parab_smul_baseU l)) ⟨_, Or.inl hV⟩
  refine hj.symm.trans ?_
  refine congrArg (i₁ hζ l) (Subtype.ext ?_)
  rw [j₁_of_VMinus hζ hsTorusX_baseU hV]
  show _ = orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ _)
  rw [← orbitMk_smul (Multiplicative.ofAdd (1 : ℤ))]
  refine congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext ?_)
  rw [HSTorus.val_smul, toAdd_ofAdd, Int.cast_one, one_mul]
  exact hP

/-- `α` is injective on the fundamental part, in the second label. -/
theorem alpha_injOn {w w' : ℝ × ℝ} (hw : w ∈ dom ζ) (hw' : w' ∈ dom ζ) (h : alpha hζ l w = alpha hζ l w') : w.2 = w'.2 := by
  rw [alpha_eq hζ l (dom_inBand hζ hw), alpha_eq hζ l (dom_inBand hζ hw')] at h
  have h1 := (isOpenEmbedding_i₁ hζ l).injective h
  have h2 := band_rep_unique (bandPt (dom_inBand hζ hw)).2 (bandPt (dom_inBand hζ hw')).2 (congrArg Subtype.val h1)
  have h3 : labelPt true w = labelPt true w' := congrArg HSTorus.val h2
  have h4 := (win_spec hw.1 (dom_win hζ hw)).2.2
  rw [h3, (win_spec hw'.1 (dom_win hζ hw')).2.2] at h4
  exact (strictMonoOn_angF.injOn (dom_win hζ hw') (dom_win hζ hw) h4).symm

theorem base_mem : ((1 / 2 : ℝ), (0 : ℝ)) ∈ leafDom hζ l ∩ strip := by
  have hs : ((1 / 2 : ℝ), (0 : ℝ)) ∈ strip := by constructor <;> norm_num
  have hs' : act (pG l)⁻¹ (1 / 2, 0) ∈ strip := act_mem_strip hs
  have hz : (act (pG l)⁻¹ (1 / 2, 0)).2 = 0 := pG_inv_zero l
  obtain ⟨h1, h2, h3⟩ := win_spec hs' (by rw [hz]; exact ⟨by norm_num, by norm_num⟩)
  refine ⟨Or.inl (Or.inr ((mem_leaf_iff hsTorusX_baseU).2 ⟨h1, h2, ?_⟩)), hs⟩
  rw [h3, hz, angF_zero, hsTorusF_baseU]

/-- **The holonomy of the surgered region.** Let `Φ` read the points `pt` on the strip, map it onto `D′`, with the fibres `{fⁿ w}`, `f x > x`. Then `f` is conjugate in `G̃` to `B̃ P̃⁻¹`. -/
theorem holonomy_conj {Φ : ℝ × ℝ → Sp hζ l} (hc : ContinuousOn Φ strip) (hr : ReadsOn (Surf hζ l) true strip Φ) (hs : SurjOn Φ strip (region hζ l))
    {f : GTilde} (hfib : ∀ w ∈ strip, ∀ w' ∈ strip, Φ w = Φ w' ↔ ∃ n : ℤ, w' = act (f ^ n) w) (hf : ∀ x, x < f x) : ∃ g : GTilde, holG ζ l = g * f * g⁻¹ := by
  haveI : T2Space (Sp hζ l) := PosposGlue.t2Space hζ hsTorusX_baseU (parab_smul_baseU l)
  have hns : ∀ p, p ∉ (Surf hζ l).sing := sing_free hζ l
  set w₀ : ℝ × ℝ := (1 / 2, 0) with hw₀
  obtain ⟨hb, hbs⟩ := base_mem hζ l
  rw [← hw₀] at hb hbs
  obtain ⟨w₁, hw₁, he⟩ := hs (show beta hζ l w₀ ∈ region hζ l by rw [beta_eq hζ l hb]; exact Or.inl ⟨_, rfl⟩)
  have hso := AnnulusNormalForm.isOpen_strip
  obtain ⟨g, hg, hloc⟩ := exists_match (b := true) hw₁ hbs he (hns _) (hc.continuousAt (hso.mem_nhds hw₁))
    ((continuousOn_beta hζ l).continuousAt ((isOpen_leafDom hζ l).mem_nhds hb)) (hr.mono (singleton_subset_iff.2 hw₁)) ((reads_beta hζ l).mono (singleton_subset_iff.2 ⟨hb, hbs⟩))
  set Φ' := Φ ∘ act g⁻¹ with hΦ'
  set F := g * f * g⁻¹ with hF
  have hc' : ContinuousOn Φ' strip := hc.comp (continuous_act _).continuousOn fun _ h => act_mem_strip h
  have hr' : ReadsOn (Surf hζ l) true strip Φ' := hr.act _
  have hFn : ∀ n : ℤ, F ^ n = g * f ^ n * g⁻¹ := fun n => conj_zpow
  have hfib' : ∀ w ∈ strip, ∀ w' ∈ strip, Φ' w = Φ' w' ↔ ∃ n : ℤ, w' = act (F ^ n) w := fun w hw w' hw' => by
    rw [hΦ', Function.comp_apply, Function.comp_apply, hfib _ (act_mem_strip hw) _ (act_mem_strip hw')]
    refine exists_congr fun n => ?_
    rw [hFn, act_mul, act_mul]
    constructor
    · intro h; rw [← h, act_act_inv]
    · rintro rfl; rw [act_inv_act]
  have hFlt : ∀ x, x < F x := fun x => by
    have := GTilde.strictMono g (hf (g⁻¹ x))
    rwa [GTilde.apply_inv_apply] at this
  -- near `w₀`
  have hW : ∀ᶠ w in 𝓝 w₀, (pG l)⁻¹ w.2 ∈ Win := by
    have : ContinuousAt (fun w : ℝ × ℝ => (pG l)⁻¹ w.2) w₀ := ((GTilde.continuous _).comp continuous_snd).continuousAt
    refine this.eventually_mem (isOpen_Ioo.mem_nhds ?_)
    show (pG l)⁻¹ 0 ∈ Win
    rw [pG_inv_zero]; exact ⟨by norm_num, by norm_num⟩
  have hbL := bL_zero_mem hζ
  have hup : ∀ᶠ w in 𝓝 w₀, 0 < w.2 → w ∈ dom ζ := by
    filter_upwards [hso.mem_nhds hbs, continuous_snd.continuousAt.eventually_mem (isOpen_Iio.mem_nhds (show w₀.2 < bL ζ 0 from hbL.1))] with w h1 h2 h3
    exact ⟨h1, h3, h2⟩
  have hdown : ∀ᶠ w in 𝓝 w₀, w.2 < 0 → act (holG ζ l) w ∈ dom ζ := by
    have : ContinuousAt (fun w : ℝ × ℝ => holG ζ l w.2) w₀ := ((GTilde.continuous _).comp continuous_snd).continuousAt
    filter_upwards [hso.mem_nhds hbs, this.eventually_mem (isOpen_Ioi.mem_nhds (show 0 < holG ζ l w₀.2 by rw [hw₀, holG_zero]; exact hbL.1))] with w h1 h2 h3
    refine ⟨act_mem_strip h1, h2, ?_⟩
    rw [← holG_zero ζ l]; exact GTilde.strictMono _ h3
  have hall := (eventually_eventually_nhds.2 hloc).and ((hW.and (hup.and hdown)).and ((isOpen_leafDom hζ l).mem_nhds hb))
  -- `Φ'` is `α` on the fundamental part
  have hline : ∀ ε : ℝ, Tendsto (fun t : ℝ => ((1 / 2 : ℝ), ε * t)) (𝓝[>] 0) (𝓝 w₀) := fun ε => by
    have : Continuous fun t : ℝ => ((1 / 2 : ℝ), ε * t) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [mul_zero] at h
  have hEq : EqOn Φ' (alpha hζ l) (dom ζ) := by
    obtain ⟨t, ⟨h1, ⟨h2, h3, -⟩, h4⟩, h5⟩ := (((hline 1).eventually hall).and self_mem_nhdsWithin).exists
    have h5' : (0 : ℝ) < 1 * t := by rw [one_mul]; exact h5
    have hd := h3 h5'
    refine eqOn_of_reads isOpen_dom isPreconnected_dom dom_subset (fun _ _ => hns _) (hc'.mono dom_subset)
      ((continuousOn_alpha hζ l).mono fun w h => dom_inBand hζ h) (hr'.mono dom_subset) ((reads_alpha hζ l).mono fun w h => dom_inBand hζ h) hd ?_
    have h6 : ∀ᶠ w in 𝓝 ((1 / 2 : ℝ), 1 * t), (pG l)⁻¹ w.2 ∈ Win :=
      ((GTilde.continuous _).comp continuous_snd).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h2)
    filter_upwards [h1, h6, isOpen_dom.mem_nhds hd, (isOpen_leafDom hζ l).mem_nhds h4] with w a1 a2 a3 a4
    rw [← beta_eq_alpha hζ l a4 a3 a2]; exact a1
  -- below the cut leaf `Φ'` is invariant by `G̃`
  obtain ⟨t, ht, ht0⟩ := (((hline (-1)).eventually (eventually_eventually_nhds.2 hall)).and self_mem_nhdsWithin).exists
  have ht0' : (0 : ℝ) < t := ht0
  set p : ℝ × ℝ := (1 / 2, -1 * t) with hp
  have hpn : p.2 < 0 := by show -1 * t < 0; linarith
  have hinv : ∀ᶠ w in 𝓝 p, w ∈ strip ∧ Φ' w = Φ' (act (holG ζ l) w) := by
    filter_upwards [ht, continuous_snd.continuousAt.eventually_mem (isOpen_Iio.mem_nhds hpn)] with w ⟨a1, ⟨a2, _, a3⟩, a4⟩ a5
    have hd := a3 a5
    have hs' : w ∈ strip := by
      have := act_mem_strip (g := (holG ζ l)⁻¹) hd.1
      rwa [act_inv_act] at this
    refine ⟨hs', ?_⟩
    rw [hEq hd, ← beta_eq_alpha_holG hζ l a4 hs' hd a2 a5]
    exact a1.self_of_nhds
  obtain ⟨hps, hpe⟩ := hinv.self_of_nhds
  obtain ⟨n, hn⟩ := (hfib' _ hps _ (act_mem_strip hps)).1 hpe
  have hGF : holG ζ l = F ^ n := by
    have hh : act ((holG ζ l)⁻¹ * F ^ n) p = p := by rw [act_mul, ← hn, act_inv_act]
    have h1 : Tendsto (act ((holG ζ l)⁻¹ * F ^ n)) (𝓝 p) (𝓝 p) := by
      have := (continuous_act ((holG ζ l)⁻¹ * F ^ n)).tendsto p; rwa [hh] at this
    have h2 := eq_one_of_local (φ := Φ') hps hh hr' (hns _) (by
      filter_upwards [h1.eventually hinv, hinv] with w a1 a2
      rw [a1.2, act_mul, act_act_inv]
      exact ((hfib' _ a2.1 _ (act_mem_strip a2.1)).2 ⟨n, rfl⟩).symm)
    exact (eq_of_inv_mul_eq_one h2)
  have hG0 : 0 < holG ζ l 0 := by rw [holG_zero]; exact hbL.1
  have hFmono : ∀ k : ℕ, 0 ≤ (F ^ k) 0 := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact le_refl _
    | succ k ih => rw [pow_succ', GTilde.coe_mul_apply]; exact ih.trans (hFlt _).le
  have hn1 : 1 ≤ n := by
    by_contra hlt
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have h1 : (F ^ k) (holG ζ l 0) = 0 := by
      rw [hGF, ← GTilde.coe_mul_apply, ← zpow_natCast, ← zpow_add, ← hk, neg_add_cancel, zpow_zero]; rfl
    exact absurd ((GTilde.strictMono (F ^ k)) hG0) (not_lt.2 (h1.trans_le (hFmono k)))
  have hn2 : n = 1 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n - 2 by omega)
    have hlt : F 0 < bL ζ 0 := by
      rw [← holG_zero ζ l, hGF, show n = 1 + (1 + (k : ℤ)) by omega, zpow_add, zpow_one, GTilde.coe_mul_apply, zpow_add, zpow_one, GTilde.coe_mul_apply, zpow_natCast]
      exact GTilde.strictMono F ((hFmono k).trans_lt (hFlt _))
    have hF0 : ContinuousAt (fun w : ℝ × ℝ => F w.2) w₀ := ((GTilde.continuous _).comp continuous_snd).continuousAt
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := (((hline 1).eventually (hup.and (hF0.eventually_mem (isOpen_Iio.mem_nhds hlt)))).and self_mem_nhdsWithin).exists
    have h3' : (0 : ℝ) < 1 * t := by rw [one_mul]; exact h3
    have hd := h1 h3'
    have hd' : act F (1 / 2, 1 * t) ∈ dom ζ := ⟨act_mem_strip hd.1, h3'.trans (hFlt _), h2⟩
    have h4 : Φ' (1 / 2, 1 * t) = Φ' (act F (1 / 2, 1 * t)) := (hfib' _ hd.1 _ hd'.1).2 ⟨1, by rw [zpow_one]⟩
    rw [hEq hd, hEq hd'] at h4
    exact (hFlt _).ne (alpha_injOn hζ l hd hd' h4)
  exact ⟨g, by rw [hGF, hn2, zpow_one]⟩

end Surgered

end PartB

/-! ## 3. The angle of `B̃ P̃⁻¹` -/

section PartC

open GX.AnnulusNormalForm (strip closedStrip labelPt futPt)
open GX.ConeRecutCircle (lor lor_mul lor_inv lor_surjective)

section Angle

open PosposLeaf PosposCausal

/-- Half the trace of the holonomy: `cosh(ζ/2) + λ sinh(ζ/2)`. -/
def halfTrace (ζ l : ℝ) : ℝ := Real.cosh (ζ / 2) + l * Real.sinh (ζ / 2)

/-- **The cone angle** `θ(ζ, λ) = 2 arccos(cosh(ζ/2) + λ sinh(ζ/2))`. -/
def coneθ (ζ l : ℝ) : ℝ := 2 * Real.arccos (halfTrace ζ l)

variable {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ}

include hζ in
/-- The window of `λ` is where `|tr| < 2`. -/
theorem halfTrace_mem (h1 : -(Real.tanh (ζ / 4))⁻¹ < l) (h2 : l < -Real.tanh (ζ / 4)) : halfTrace ζ l ∈ Ioo (-1 : ℝ) 1 := by
  have hs : 0 < Real.sinh (ζ / 4) := Real.sinh_pos_iff.2 (by linarith)
  have hc : 0 < Real.cosh (ζ / 4) := Real.cosh_pos _
  have e1 : Real.cosh (ζ / 2) = 1 + 2 * Real.sinh (ζ / 4) ^ 2 := by
    rw [show ζ / 2 = 2 * (ζ / 4) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  have e2 : Real.sinh (ζ / 2) = 2 * Real.sinh (ζ / 4) * Real.cosh (ζ / 4) := by
    rw [show ζ / 2 = 2 * (ζ / 4) by ring, Real.sinh_two_mul]
  have e3 := Real.cosh_sq (ζ / 4)
  rw [Real.tanh_eq_sinh_div_cosh] at h1 h2
  rw [inv_div, neg_lt, ← sub_pos] at h1
  have h1' : 0 < Real.cosh (ζ / 4) + l * Real.sinh (ζ / 4) := by
    have := mul_pos h1 hs
    rw [sub_mul, div_mul_cancel₀ _ hs.ne'] at this; linarith
  have h2' : Real.sinh (ζ / 4) + l * Real.cosh (ζ / 4) < 0 := by
    rw [lt_neg, ← sub_pos] at h2
    have := mul_pos h2 hc
    rw [sub_mul, div_mul_cancel₀ _ hc.ne'] at this; linarith
  rw [halfTrace, e1, e2]
  constructor
  · nlinarith [mul_pos hc h1']
  · nlinarith [mul_pos hs (neg_pos.2 h2')]

include hζ in
theorem coneθ_mem (h1 : -(Real.tanh (ζ / 4))⁻¹ < l) (h2 : l < -Real.tanh (ζ / 4)) : coneθ ζ l ∈ Ioo 0 (2 * Real.pi) := by
  obtain ⟨a, b⟩ := halfTrace_mem hζ h1 h2
  exact ⟨mul_pos two_pos (Real.arccos_pos.2 b), by have := Real.arccos_lt_pi.2 a; rw [coneθ]; linarith⟩

include hζ in
/-- **`B̃ P̃⁻¹` is conjugate to the rotation lift of angle `θ(ζ, λ)`**, in the window of `λ`. -/
theorem isRotLift_holG (h1 : -(Real.tanh (ζ / 4))⁻¹ < l) (h2 : l < -Real.tanh (ζ / 4)) : ∃ κ : GTilde, holG ζ l = κ * GTilde.rot (coneθ ζ l) * κ⁻¹ := by
  obtain ⟨a, b⟩ := halfTrace_mem hζ h1 h2
  set A : SL(2, ℝ) := boostSL1 ζ * slUpper (2 * l) with hA
  have hsh : 0 < Real.sinh (ζ / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hAm : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.cosh (ζ / 2), Real.cosh (ζ / 2) * (2 * l) + Real.sinh (ζ / 2);
      Real.sinh (ζ / 2), Real.sinh (ζ / 2) * (2 * l) + Real.cosh (ζ / 2)] := by
    rw [hA, Matrix.SpecialLinearGroup.coe_mul]
    show !![_, _; _, _] * !![_, _; _, _] = _
    rw [Matrix.mul_fin_two]; simp
  have htr : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = 2 * halfTrace ζ l := by
    rw [hAm, Matrix.trace_fin_two_of, halfTrace]; ring
  obtain ⟨P, hP⟩ : ∃ P : SL(2, ℝ), A = P * slRot (Real.arccos (halfTrace ζ l)) * P⁻¹ := by
    refine sl_exists_conj_of_trace_eq (A := slRot (Real.arccos (halfTrace ζ l))) (B := A) ?_ ⟨1, 0, ?_⟩ ⟨1, 0, ?_⟩
    · rw [htr]
      simp only [slRot, Matrix.trace_fin_two_of]
      rw [Real.cos_arccos a.le b.le]; ring
    · have := Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 b) (Real.arccos_lt_pi.2 a)
      simpa [slQuad, slRot] using this
    · simpa [slQuad, hAm] using hsh
  have hto : GTilde.toPSL (holG ζ l) = pslMk P * GTilde.toPSL (GTilde.rot (coneθ ζ l)) * (pslMk P)⁻¹ := by
    rw [GTilde.toPSL_rot, coneθ, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), ← pslMk_conj, ← hP, hA, holG, map_mul, map_inv, bG, pG,
      GTilde.toPSL_ofLift, GTilde.toPSL_ofLift]
    have : slUpper (2 * l) = (slUpper (-(2 * l)))⁻¹ := by rw [GX.slUpper_inv, neg_neg]
    rw [this]; rfl
  obtain ⟨κ, n, -, hn⟩ := GTilde.exists_delta_zpow_of_toPSL_conj hto
  have h0 : holG ζ l 0 ∈ Ioo (0 : ℝ) 1 := by
    rw [holG_zero]; have := bL_zero_mem hζ; exact ⟨this.1, by linarith [this.2]⟩
  have hθ := coneθ_mem hζ h1 h2
  have hpi := Real.pi_pos
  have h3 : (κ * GTilde.rot (coneθ ζ l) * κ⁻¹) 0 ∈ Ioo (0 : ℝ) 1 := by
    rw [GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.rot_apply]
    have e1 : 0 < coneθ ζ l / (2 * Real.pi) := div_pos hθ.1 (by positivity)
    have e2 : coneθ ζ l / (2 * Real.pi) < 1 := (div_lt_one (by positivity)).2 hθ.2
    have e3 : κ (κ⁻¹ 0) = 0 := GTilde.apply_inv_apply κ 0
    constructor
    · have := GTilde.strictMono κ (show κ⁻¹ 0 < κ⁻¹ 0 + coneθ ζ l / (2 * Real.pi) by linarith)
      rwa [e3] at this
    · have := GTilde.strictMono κ (show κ⁻¹ 0 + coneθ ζ l / (2 * Real.pi) < κ⁻¹ 0 + (1 : ℤ) by push_cast; linarith)
      rwa [GTilde.map_add_int, e3, zero_add, Int.cast_one] at this
  have hn0 : n = 0 := by
    rw [hn, GTilde.coe_mul_apply, GTilde.delta_zpow_apply] at h0
    have a1 : (n : ℝ) < 1 := by linarith [h0.2, h3.1]
    have a2 : (-1 : ℝ) < n := by linarith [h0.1, h3.2]
    have a3 : n < 1 := by exact_mod_cast a1
    have a4 : -1 < n := by exact_mod_cast a2
    omega
  exact ⟨κ, by rw [hn, hn0, zpow_zero, one_mul]⟩

include hζ in
/-- **Every angle of `]0, 2π[` is `θ(ζ, λ)` for one `λ` of the window.** -/
theorem exists_coneθ_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) : ∃ l : ℝ, -(Real.tanh (ζ / 4))⁻¹ < l ∧ l < -Real.tanh (ζ / 4) ∧ coneθ ζ l = θ := by
  have hs : 0 < Real.sinh (ζ / 4) := Real.sinh_pos_iff.2 (by linarith)
  have hc : 0 < Real.cosh (ζ / 4) := Real.cosh_pos _
  have hsh : 0 < Real.sinh (ζ / 2) := Real.sinh_pos_iff.2 (by linarith)
  have e1 : Real.cosh (ζ / 2) = 1 + 2 * Real.sinh (ζ / 4) ^ 2 := by
    rw [show ζ / 2 = 2 * (ζ / 4) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  have e2 : Real.sinh (ζ / 2) = 2 * Real.sinh (ζ / 4) * Real.cosh (ζ / 4) := by
    rw [show ζ / 2 = 2 * (ζ / 4) by ring, Real.sinh_two_mul]
  have e3 := Real.cosh_sq (ζ / 4)
  set l := (Real.cos (θ / 2) - Real.cosh (ζ / 2)) / Real.sinh (ζ / 2) with hl
  have hls : l * Real.sinh (ζ / 2) = Real.cos (θ / 2) - Real.cosh (ζ / 2) := div_mul_cancel₀ _ hsh.ne'
  have hh : halfTrace ζ l = Real.cos (θ / 2) := by rw [halfTrace, hls]; ring
  have m1 : θ / 2 ∈ Icc 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have c1 : Real.cos (θ / 2) < 1 := by
    rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ m1 (by linarith [hθ.1])
  have c2 : -1 < Real.cos (θ / 2) := by
    rw [← Real.cos_pi]; exact Real.strictAntiOn_cos m1 ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [hθ.2])
  rw [e2, e1] at hls
  refine ⟨l, ?_, ?_, ?_⟩
  · rw [Real.tanh_eq_sinh_div_cosh, inv_div, neg_lt, ← sub_pos]
    have h1 : 0 < Real.cosh (ζ / 4) + l * Real.sinh (ζ / 4) := by
      by_contra h
      nlinarith [mul_nonneg hc.le (neg_nonneg.2 (not_lt.1 h))]
    have h2 : Real.cosh (ζ / 4) / Real.sinh (ζ / 4) - -l = (Real.cosh (ζ / 4) + l * Real.sinh (ζ / 4)) / Real.sinh (ζ / 4) := by field_simp; ring
    rw [h2]; exact div_pos h1 hs
  · rw [Real.tanh_eq_sinh_div_cosh, lt_neg, ← sub_pos]
    have h1 : Real.sinh (ζ / 4) + l * Real.cosh (ζ / 4) < 0 := by
      by_contra h
      nlinarith [mul_nonneg hs.le (not_lt.1 h)]
    have h2 : -l - Real.sinh (ζ / 4) / Real.cosh (ζ / 4) = -(Real.sinh (ζ / 4) + l * Real.cosh (ζ / 4)) / Real.cosh (ζ / 4) := by field_simp; ring
    rw [h2]; exact div_pos (neg_pos.2 h1) hc
  · rw [coneθ, hh, Real.arccos_cos m1.1 m1.2]; ring

/-- The instance `ζ = 1`, `λ = −1` is in the window, with half trace `e^{−1/2}`. -/
theorem window_one : -(Real.tanh (1 / 4))⁻¹ < (-1 : ℝ) ∧ (-1 : ℝ) < -Real.tanh (1 / 4) ∧ halfTrace 1 (-1) = Real.exp (-(1 / 2)) := by
  have h1 := Real.tanh_lt_one (1 / 4)
  have h2 : 0 < Real.tanh (1 / 4) := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (by norm_num)) (Real.cosh_pos _)
  refine ⟨neg_lt_neg ((one_lt_inv₀ h2).2 h1), neg_lt_neg h1, ?_⟩
  rw [halfTrace, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]

end Angle

end PartC

/-! ## 4. The past circles of `S̄₂` -/

section PartD

open GX.AnnulusNormalForm (strip closedStrip labelPt futPt)
open GX.ConeRecutCircle (lor lor_mul lor_inv lor_surjective)

section Transfer

open GX.AnnulusIso GX.DeSitterSide GX.RegionGraph PosposBothAssembly PhotonSides

/-- **Adjacency along a circle gives the hypotheses of the de Sitter side.** -/
theorem hyps_of_adjacent {M : Type*} [TopologicalSpace M] [CompactSpace M] {A : SingularHSStructure M} {T H C : Set M} {b : Bool} (hA : IsSingularHSSurface M A)
    (hc : A.IsCausal) (hT : T ∈ A.dsRegions) (hH : H ∈ A.hypRegions b) (hbtz : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (h : IsAdjacentAlong A T H C) : Hyps A T C b := by
  have hhd := not_highDegree_of_isCausal hc
  have hS := sides_of_isAdjacentAlong hA hhd hT hH h
  have hZ := mem_nonisolatedComponents_of_sides hA hhd h.component hS
  refine ⟨inferInstance, hA, hhd, hT, fun ⟨γ, hγ, _⟩ => hc.2 ⟨γ, hγ⟩, hbtz, hZ, ?_, h.circle⟩
  obtain ⟨x, hx, hC⟩ := h.component
  have hxC : x ∈ C := hC ▸ mem_connectedComponentIn hx
  exact ⟨x, ⟨hxC, hS.closure_ds hxC⟩, hS.sign hxC⟩

variable {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ)

open PosposCausal in
/-- **The holonomy of the circles of a region isomorphic to `D′`** is `B̃ P̃⁻¹`. -/
theorem hasSideHolonomy_of_iso {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z Z₁ : Set M} (h : Hyps A T Z true) (h₁ : Hyps A T Z₁ false)
    {κ : OpenPartialHomeomorph (Sp hζ l) M} (hκ : (Surf hζ l).IsIso A κ) (hsrc : region hζ l ⊆ κ.source) (himg : κ '' region hζ l = T) :
    HasSideHolonomy A T Z true (holG ζ l) := by
  haveI := h.surface.1.t2Space
  obtain ⟨f, E, D, hP, hD, hf⟩ := exists_hasSideHolonomy h
  obtain ⟨E₁, Ψ, -, hΨ⟩ := AnnulusNormalForm.exists_form h h₁ hP hf
  have hsur := (bijective_of_two h h₁ hP).2
  have hflt := (AnnulusNormalForm.holonomy_sign hsur hf).1 hD
  have hTt : T ⊆ κ.target := by rw [← himg]; rintro _ ⟨p, hp, rfl⟩; exact κ.map_source (hsrc hp)
  have hΨc : ContinuousOn Ψ strip := by
    have := hΨ.homeo.continuous
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp this
  have hκs := hκ.symm
  refine (HasSideHolonomy.iff_conj h ⟨E, D, hP, hD, hf⟩).2 (holonomy_conj hζ l (Φ := κ.symm ∘ Ψ) ?_ ?_ ?_ ?_ hflt)
  · exact κ.symm.continuousOn.comp hΨc fun w hw => hTt (hΨ.mapsTo hw)
  · intro w hw e he hwe
    have hwt := hTt (hΨ.mapsTo hw)
    have hns : Ψ w ∉ A.sing := fun hs => sing_free hζ l _ ((hκs.1 _ hwt).2 hs)
    obtain ⟨e', he', hwe'⟩ := A.exists_chart hns
    obtain ⟨G, hG⟩ := hΨ.reads_open hw he' hwe'
    obtain ⟨g, hg⟩ := hκs.2 _ hwt hns e' he' hwe' e he hwe
    refine ⟨g * G, ?_⟩
    filter_upwards [hG, (hΨc.continuousAt (AnnulusNormalForm.isOpen_strip.mem_nhds hw)).eventually hg] with u a1 a2
    rw [Function.comp_apply, a2, a1, mul_smul]
  · rintro p hp
    obtain ⟨w, hw, he⟩ := hΨ.surjOn (himg ▸ mem_image_of_mem κ hp)
    exact ⟨w, hw, by rw [Function.comp_apply, he, κ.left_inv (hsrc hp)]⟩
  · intro w hw w' hw'
    refine Iff.trans ?_ (hΨ.eq_iff w (AnnulusNormalForm.strip_subset hw) w' (AnnulusNormalForm.strip_subset hw'))
    exact ⟨fun h => κ.symm.injOn (hTt (hΨ.mapsTo hw)) (hTt (hΨ.mapsTo hw')) h, fun h => congrArg κ.symm h⟩

end Transfer

section Double

open PosposGlue hiding strip
open GX.AnnulusIso GX.DeSitterSide PosposBothAssembly PosposCausal PosposBoth PosposBothComplete PosposComplete PhotonSides

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU} {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ}
  {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}

/-- The two de Sitter regions `T₁`, `T₂` of `S̄₂`. -/
def dsReg (Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)) (i : Bool) : Set (SbarSpace D hζ) := cond i (Ψ '' DI hζ l) (Ψ '' DJ hζ l)

/-- The circle of photons of sign `b` beside `T_i`. -/
def circOf (Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)) (i b : Bool) : Set (SbarSpace D hζ) :=
  cond i (circ D hζ Ψ b) (Tbar D hζ '' circ D hζ Ψ b)

theorem dsReg_disjoint_sing (h : Assembled D hζ l Ψ) (i : Bool) : dsReg Ψ i ∩ (Sbar D hζ).sing = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have h1 : x ∈ (Sbar D hζ).singᶜ := by
    rw [← h.isFullIso.target_eq]
    have hs : ∀ y, y ∈ Ψ.source := fun y => by rw [h.isFullIso.source_eq]; trivial
    cases i <;> obtain ⟨y, -, rfl⟩ := hx.1 <;> exact Ψ.map_source (hs y)
  exact h1 hx.2

/-- **The hypotheses on the de Sitter side hold for the four circles of `S̄₂`.** -/
theorem hyps_dsReg (h : Assembled D hζ l Ψ) (hl : l < -Real.tanh (ζ / 4)) (i b : Bool) : Hyps (Sbar D hζ) (dsReg Ψ i) (circOf Ψ i b) b := by
  haveI := h.compactSpace
  have hH : (Sbar D hζ).hypPart b ∈ (Sbar D hζ).hypRegions b := by rw [(h.hypRegions_eq b).1]; rfl
  have hT : dsReg Ψ i ∈ (Sbar D hζ).dsRegions := by rw [h.dsRegions_eq]; cases i; exacts [Or.inr rfl, Or.inl rfl]
  refine hyps_of_adjacent h.isSingularHSSurface (h.isCausal_iff.2 hl) hT hH (fun x hx => ?_) ?_
  · rw [dsReg_disjoint_sing h i] at hx; exact hx.elim
  · cases i
    exacts [(h.adjacent b).2.2.1, (h.adjacent b).1]

/-- `ι₁`, `ι₂ : O → S₂`. -/
def copy (hζ : 0 < ζ) (l : ℝ) (i : Bool) : O hζ l → S₂Space hζ l := cond i (ι₁ hζ l) (ι₂ hζ l)

theorem exists_copyIso (h : IsRegIso (S₂ hζ l) (Sbar D hζ) Ψ) (i : Bool) : ∃ κ : OpenPartialHomeomorph (Sp hζ l) (SbarSpace D hζ),
    (Surf hζ l).IsIso (Sbar D hζ) κ ∧ κ.source = O hζ l ∧ κ '' region hζ l = dsReg Ψ i := by
  have hj : (AO hζ l).IsIsoEmbedding (S₂ hζ l).toChart (copy hζ l i) := by
    cases i; exacts [PosposBothRegions.isIsoEmbedding_ι₂ hζ l, PosposBothRegions.isIsoEmbedding_ι₁ hζ l]
  obtain ⟨ψ, hψs, hψ, hiso⟩ := hj
  obtain ⟨p, hp⟩ := region_nonempty hζ l
  have hne : Nonempty (O hζ l) := ⟨⟨p, region_subset_O hζ l hp⟩⟩
  set k₁ := (O hζ l).openPartialHomeomorphSubtypeCoe hne
  have h1 : (Surf hζ l).IsIso ((Surf hζ l).restrictTo (O hζ l)) k₁.symm := (SingularHSStructure.isIso_restrictTo _ _ hne).symm
  have h2 : ((Surf hζ l).restrictTo (O hζ l)).IsIso (S₂ hζ l) ψ := hiso
  have hs1 : (k₁.symm.trans (ψ.trans Ψ)).source = O hζ l := by
    ext x
    simp [k₁, hψs, h.source_eq]
  refine ⟨k₁.symm.trans (ψ.trans Ψ), h1.trans (h2.trans h.isIso), hs1, ?_⟩
  have hv : ∀ q : O hζ l, k₁.symm (q : Sp hζ l) = q := fun q => k₁.left_inv (by simp [k₁])
  have key : ∀ q : O hζ l, (k₁.symm.trans (ψ.trans Ψ)) (q : Sp hζ l) = Ψ (copy hζ l i q) := fun q => by
    rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply, hv, hψ]
  have hD : dsReg Ψ i = Ψ '' (copy hζ l i '' regionO hζ l) := by cases i <;> rfl
  rw [hD]
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨⟨q, region_subset_O hζ l hq⟩, hq, rfl⟩, (key ⟨q, region_subset_O hζ l hq⟩).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, key q⟩

/-- **The holonomy of the four circles of `S̄₂`, read from the side of the de Sitter regions**, is `B̃ P̃⁻¹`. -/
theorem hasSideHolonomy_dsReg (h : Assembled D hζ l Ψ) (hl : l < -Real.tanh (ζ / 4)) (i b : Bool) :
    HasSideHolonomy (Sbar D hζ) (dsReg Ψ i) (circOf Ψ i b) b (holG ζ l) := by
  obtain ⟨κ, hκ, hs, him⟩ := exists_copyIso h.isFullIso.toIsRegIso i
  have h1 := hasSideHolonomy_of_iso hζ l (hyps_dsReg h hl i true) (hyps_dsReg h hl i false) hκ (by rw [hs]; exact region_subset_O hζ l) him
  cases b
  · exact h1.other (hyps_dsReg h hl i true) (hyps_dsReg h hl i false)
  · exact h1

/-- **(A) The circles of photons of `S̄₂` are elliptic of angle `θ(ζ, λ) ∈ ]0, 2π[`, read from the side of `T₁` and of `T₂`**, for `−coth(ζ/4) < λ < −tanh(ζ/4)`. -/
theorem isEllipticOfAngle_dsReg (h : Assembled D hζ l Ψ) (h1 : -(Real.tanh (ζ / 4))⁻¹ < l) (h2 : l < -Real.tanh (ζ / 4)) (i b : Bool) :
    IsEllipticOfAngle (Sbar D hζ) (dsReg Ψ i) (circOf Ψ i b) b (coneθ ζ l) := by
  obtain ⟨κ, hκ⟩ := isRotLift_holG hζ h1 h2
  refine (isEllipticOfAngle_iff_rot (hyps_dsReg h h2 i b)).2 ((HasSideHolonomy.iff_conj (hyps_dsReg h h2 i b) (hasSideHolonomy_dsReg h h2 i b)).2 ⟨κ⁻¹, ?_⟩)
  rw [hκ]; group

end Double

end PartD

/-! ## 5. Gluing two copies of `N` to `M` along two open sets -/

section PartE

section Glue

open GX.SingularChartStructure

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- **HS-isomorphisms are local.** -/
theorem isIso_of_local {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M} {B : SingularHSStructure N} {φ : OpenPartialHomeomorph M N}
    (h : ∀ x ∈ φ.source, ∃ ψ : OpenPartialHomeomorph M N, x ∈ ψ.source ∧ A.IsIso B ψ ∧ φ =ᶠ[𝓝 x] ψ) : A.IsIso B φ := by
  refine ⟨fun x hx => ?_, fun x hx hxA e he hxe e' he' hxe' => ?_⟩
  · obtain ⟨ψ, h1, h2, h3⟩ := h x hx
    rw [h3.self_of_nhds]; exact h2.1 x h1
  · obtain ⟨ψ, h1, h2, h3⟩ := h x hx
    rw [h3.self_of_nhds] at hxe'
    obtain ⟨g, hg⟩ := h2.2 x h1 hxA e he hxe e' he' hxe'
    exact ⟨g, by filter_upwards [hg, h3] with y a1 a2; rw [a2, a1]⟩

theorem isOpenEmbedding_copy (i : Bool) : IsOpenEmbedding fun n : N => (n, i) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => congrArg Prod.fst h) fun U hU => ?_
  have : (fun n : N => (n, i)) '' U = U ×ˢ {i} := by ext ⟨a, b⟩; simp [eq_comm]
  rw [this]; exact hU.prod (isOpen_discrete _)

/-- **Two disjoint copies of a singular HS-surface.** -/
def twoCopies (A : SingularHSStructure N) : SingularHSStructure (N × Bool) where
  sing := A.sing ×ˢ univ
  atlas := {c | ∃ i : Bool, ∃ e ∈ A.atlas, ∃ hn : Nonempty N, c = transChart (isOpenEmbedding_copy i) hn e}
  compatible := by
    rintro c ⟨i, e, he, hn, rfl⟩ c' ⟨i', e', he', hn', rfl⟩
    refine symm_trans_mem_gxGroupoid fun z hz => ?_
    obtain ⟨x, -, rfl⟩ := exists_of_mem_transChart_source _ hn e hz.1
    obtain ⟨y, -, hxy⟩ := exists_of_mem_transChart_source _ hn' e' hz.2
    obtain rfl : i' = i := congrArg Prod.snd hxy
    exact transChart_compat_self _ hn hn' (A.compatible e he e' he') hz
  support_eq := by
    ext ⟨x, i⟩
    rw [mem_support, mem_compl_iff]
    constructor
    · rintro ⟨c, ⟨i', e, he, hn, rfl⟩, hz⟩ hs
      obtain ⟨y, hy, hxy⟩ := exists_of_mem_transChart_source _ hn e hz
      obtain rfl : y = x := congrArg Prod.fst hxy
      exact (A.toChart.notMem_sing_of_mem_chartSource he hy) hs.1
    · intro hz
      obtain ⟨e, he, hxe⟩ := A.exists_chart (x := x) fun h => hz ⟨h, trivial⟩
      exact ⟨_, ⟨i, e, he, ⟨x⟩, rfl⟩, (mem_transChart_source_iff (isOpenEmbedding_copy i) _ e).2 hxe⟩

/-- The `i`-th copy, as an open partial homeomorphism. -/
def copyHom [hn : Nonempty N] (i : Bool) : OpenPartialHomeomorph N (N × Bool) := (isOpenEmbedding_copy i).toOpenPartialHomeomorph _

theorem isIso_copyHom [hn : Nonempty N] (A : SingularHSStructure N) (i : Bool) : A.IsIso (twoCopies A) (copyHom i) := by
  refine ⟨fun x _ => ?_, fun x _ _ e he hxe e' he' hxe' => ?_⟩
  · show ((x, i) : N × Bool) ∈ A.sing ×ˢ univ ↔ _
    simp
  · obtain ⟨i', e₀, he₀, hn', rfl⟩ := he'
    have hxe'' : ((x, i) : N × Bool) ∈ (transChart (isOpenEmbedding_copy i') hn' e₀).source := hxe'
    obtain ⟨y, hy, hxy⟩ := exists_of_mem_transChart_source _ hn' e₀ hxe''
    obtain rfl : i' = i := congrArg Prod.snd hxy
    obtain rfl : y = x := congrArg Prod.fst hxy
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e₀ he₀) hxe hy
    refine ⟨g, hg.mono fun u hu => ?_⟩
    have := transChart_apply (isOpenEmbedding_copy i') hn' e₀ u
    exact this.trans hu

/-- **The gluing of `M₁` and `M₂` along an HS-isomorphism `Φ` between open sets**: if every point off `Φ.source` and every point off `Φ.target` have neighbourhoods that no pair `(w, Φ w)` meets, there is a Hausdorff space `X` with a singular HS-structure, `M₁` and `M₂` embedded in it, `J x = K y` exactly for `y = Φ x`. -/
theorem exists_glue {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂] [T2Space M₁] [T2Space M₂] {A₁ : SingularHSStructure M₁} {A₂ : SingularHSStructure M₂}
    {Φ : OpenPartialHomeomorph M₁ M₂} (hΦ : A₁.IsIso A₂ Φ) (hne : Φ.source.Nonempty)
    (hsep : ∀ x ∉ Φ.source, ∀ y ∉ Φ.target, ∃ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 y, ∀ w ∈ Φ.source, w ∈ V → Φ w ∉ V') :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (B : SingularHSStructure X) (J : OpenPartialHomeomorph M₁ X) (K : OpenPartialHomeomorph M₂ X),
      J.source = univ ∧ K.source = univ ∧ A₁.IsIso B J ∧ A₂.IsIso B K ∧ (∀ z, (∃ x, J x = z) ∨ ∃ y, K y = z) ∧
      ∀ x y, J x = K y ↔ x ∈ Φ.source ∧ Φ x = y := by
  set W : Opens M₁ := ⟨Φ.source, Φ.open_source⟩ with hW
  obtain ⟨x₀, hx₀⟩ := hne
  haveI hWn : Nonempty W := ⟨⟨x₀, hx₀⟩⟩
  haveI : Nonempty M₁ := ⟨x₀⟩
  haveI : Nonempty M₂ := ⟨Φ x₀⟩
  set k := W.openPartialHomeomorphSubtypeCoe hWn with hk
  have h₁ : (A₁.restrictTo W).toChart.IsIsoEmbedding A₁.toChart (Subtype.val : W → M₁) := ⟨k, by simp [hk], rfl, A₁.isIso_restrictTo W hWn⟩
  have h₂ : (A₁.restrictTo W).toChart.IsIsoEmbedding A₂.toChart (fun w : W => Φ w) :=
    ⟨k.trans Φ, by ext x; simp [hk], rfl, (A₁.isIso_restrictTo W hWn).trans hΦ⟩
  have i₁ := h₁.isOpenEmbedding.injective
  have i₂ := h₂.isOpenEmbedding.injective
  have hr₁ : range (Subtype.val : W → M₁) = Φ.source := Subtype.range_coe
  have hr₂ : range (fun w : W => Φ w) = Φ.target := by
    rw [← Φ.image_source_eq_target]
    ext y; constructor
    · rintro ⟨w, rfl⟩; exact ⟨w, w.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  have ht : T2Space (Causal.Gluing (Subtype.val : W → M₁) (fun w : W => Φ w)) := by
    refine (t2Space_glue_iff h₁ h₂).2 ⟨inferInstance, inferInstance, fun x y ⟨hx, hy, h⟩ => ?_⟩
    rw [hr₁, Φ.open_source.frontier_eq] at hx
    rw [hr₂, Φ.open_target.frontier_eq] at hy
    obtain ⟨V, hV, V', hV', h'⟩ := hsep x hx.2 y hy.2
    obtain ⟨w, hw, hw'⟩ := h V hV V' hV'
    exact h' w w.2 hw hw'
  obtain ⟨J, hJ, hJe, hJi⟩ := isIsoEmbedding_glue_ι₁ h₁ h₂
  obtain ⟨K, hK, hKe, hKi⟩ := isIsoEmbedding_glue_ι₂ h₁ h₂
  refine ⟨_, inferInstance, ht, SingularHSStructure.ofChart (SingularChartStructure.glue h₁ h₂), J, K, hJ, hK, hJi, hKi, fun z => ?_, fun x y => ?_⟩
  · rw [hJe, hKe]
    rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]
  · rw [hJe, hKe, Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂]
    constructor
    · rintro ⟨w, rfl, rfl⟩; exact ⟨w.2, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, rfl, h2⟩

/-- **`M` with an open set `Y` kept, and the open set `V` of two copies of `N` glued to it along `Φ_i : T_i → T'_i`**: the picture of the glued surface `X`, with `B` on it; `J` embeds `Y`, `K i` the `i`-th copy of `V`. -/
structure IsCapped (A : SingularHSStructure M) (A' : SingularHSStructure N) (Y : Set M) (V : Set N) (Φ : Bool → OpenPartialHomeomorph M N) {X : Type} [TopologicalSpace X]
    (B : SingularHSStructure X) (J : OpenPartialHomeomorph M X) (K : Bool → OpenPartialHomeomorph N X) : Prop where
  source_J : J.source = Y
  source_K : ∀ i, (K i).source = V
  iso_J : A.IsIso B J
  iso_K : ∀ i, A'.IsIso B (K i)
  cover : ∀ z, (∃ x ∈ Y, J x = z) ∨ ∃ i, ∃ y ∈ V, K i y = z
  glue : ∀ i, ∀ x ∈ Y, ∀ y ∈ V, J x = K i y ↔ x ∈ (Φ i).source ∧ Φ i x = y
  disj : ∀ i i', ∀ y ∈ V, ∀ y' ∈ V, K i y = K i' y' → i = i'

/-- **The gluing exists**, and is Hausdorff, if `T₁`, `T₂` are disjoint and contained in `Y`, their images are in `V`, and any point of `Y ∖ T_i` and any point of `V ∖ T'_i` have neighbourhoods that no pair `(w, Φ_i w)` meets. -/
theorem exists_capped [T2Space M] [T2Space N] {A : SingularHSStructure M} {A' : SingularHSStructure N} {Y : Set M} {V : Set N} (hY : IsOpen Y) (hV : IsOpen V)
    {Φ : Bool → OpenPartialHomeomorph M N} (hΦ : ∀ i, A.IsIso A' (Φ i)) (hne : ∀ i, (Φ i).source.Nonempty) (hs : ∀ i, (Φ i).source ⊆ Y) (ht : ∀ i, (Φ i).target ⊆ V)
    (hd : Disjoint (Φ true).source (Φ false).source)
    (hsep : ∀ i, ∀ x ∈ Y, x ∉ (Φ i).source → ∀ y ∈ V, y ∉ (Φ i).target → ∃ U ∈ 𝓝 x, ∃ U' ∈ 𝓝 y, ∀ w ∈ (Φ i).source, w ∈ U → Φ i w ∉ U') :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (B : SingularHSStructure X) (J : OpenPartialHomeomorph M X) (K : Bool → OpenPartialHomeomorph N X),
      IsCapped A A' Y V Φ B J K := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne true
  haveI hYn : Nonempty (⟨Y, hY⟩ : Opens M) := ⟨⟨x₀, hs _ hx₀⟩⟩
  haveI hVn : Nonempty (⟨V, hV⟩ : Opens N) := ⟨⟨Φ true x₀, ht _ ((Φ true).map_source hx₀)⟩⟩
  set U₁ : Opens M := ⟨Y, hY⟩ with hU₁
  set U₂ : Opens N := ⟨V, hV⟩ with hU₂
  set k₁ := U₁.openPartialHomeomorphSubtypeCoe hYn with hk₁
  set k₂ := U₂.openPartialHomeomorphSubtypeCoe hVn with hk₂
  have hk₁i := A.isIso_restrictTo U₁ hYn
  have hk₂i := A'.isIso_restrictTo U₂ hVn
  let F : Bool → OpenPartialHomeomorph U₁ (U₂ × Bool) := fun i => (k₁.trans ((Φ i).trans k₂.symm)).trans (copyHom i)
  have hF : ∀ i, (A.restrictTo U₁).IsIso (twoCopies (A'.restrictTo U₂)) (F i) := fun i => (hk₁i.trans ((hΦ i).trans hk₂i.symm)).trans (isIso_copyHom _ i)
  have hFs : ∀ i, ∀ x : U₁, x ∈ (F i).source ↔ (x : M) ∈ (Φ i).source := fun i x => by
    simp only [F, copyHom, OpenPartialHomeomorph.trans_source, IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ, hk₁, hk₂,
      Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter, mem_preimage, OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target, mem_inter_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, ht i ((Φ i).map_source h)⟩⟩
  have hFv : ∀ i, ∀ x : U₁, ∀ hx : (x : M) ∈ (Φ i).source, F i x = (⟨Φ i x, ht i ((Φ i).map_source hx)⟩, i) := fun i x hx => by
    refine Prod.ext ?_ rfl
    show k₂.symm (Φ i x) = _
    exact k₂.left_inv (x := ⟨Φ i x, ht i ((Φ i).map_source hx)⟩) (by simp [hk₂])
  have hFt : ∀ i, ∀ y : U₂ × Bool, y ∈ (F i).target ↔ y.2 = i ∧ (y.1 : N) ∈ (Φ i).target := fun i y => by
    constructor
    · intro hy
      have h1 := (hFs i _).1 ((F i).map_target hy)
      have h2 := hFv i _ h1
      rw [(F i).right_inv hy] at h2
      rw [h2]; exact ⟨rfl, (Φ i).map_source h1⟩
    · rintro ⟨h1, h2⟩
      have h3 := (Φ i).map_target h2
      have h4 := hFv i ⟨(Φ i).symm y.1, hs i h3⟩ h3
      have h5 : F i ⟨(Φ i).symm y.1, hs i h3⟩ = y := by
        rw [h4]; exact Prod.ext (Subtype.ext ((Φ i).right_inv h2)) h1.symm
      rw [← h5]; exact (F i).map_source ((hFs i _).2 h3)
  have hD : Disjoint (F true).source (F false).source := disjoint_left.2 fun x h h' => disjoint_left.1 hd ((hFs _ _).1 h) ((hFs _ _).1 h')
  have hDt : Disjoint (F true).target (F false).target := disjoint_left.2 fun x h h' => by
    have := ((hFt _ _).1 h).1.symm.trans ((hFt _ _).1 h').1; cases this
  let G := (F true).disjointUnion (F false) hD hDt
  have hGs : ∀ x, x ∈ G.source ↔ ∃ i, x ∈ (F i).source := fun x => by
    show x ∈ (F true).source ∪ (F false).source ↔ _
    simp [or_comm]
  have hGt : ∀ x, x ∈ G.target ↔ ∃ i, x ∈ (F i).target := fun x => by
    show x ∈ (F true).target ∪ (F false).target ↔ _
    simp [or_comm]
  have hGv : ∀ i x, x ∈ (F i).source → G x = F i x := fun i x hx => by
    show (F true).source.piecewise (F true) (F false) x = _
    cases i
    · rw [piecewise_eq_of_notMem _ _ _ fun h => disjoint_left.1 hD h hx]
    · rw [piecewise_eq_of_mem _ _ _ hx]
  have hGi : (A.restrictTo U₁).IsIso (twoCopies (A'.restrictTo U₂)) G := isIso_of_local fun x hx => by
    obtain ⟨i, hi⟩ := (hGs x).1 hx
    exact ⟨F i, hi, hF i, by filter_upwards [(F i).open_source.mem_nhds hi] with y hy; exact hGv i y hy⟩
  have hsep' : ∀ x ∉ G.source, ∀ y ∉ G.target, ∃ W ∈ 𝓝 x, ∃ W' ∈ 𝓝 y, ∀ w ∈ G.source, w ∈ W → G w ∉ W' := by
    intro x hx y hy
    obtain ⟨n, i⟩ := y
    obtain ⟨O, hO, O', hO', h⟩ := hsep i x x.2 (fun h => hx ((hGs x).2 ⟨i, (hFs i x).2 h⟩)) n n.2 (fun h => hy ((hGt _).2 ⟨i, (hFt i _).2 ⟨rfl, h⟩⟩))
    refine ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt.preimage_mem_nhds hO, (Subtype.val ⁻¹' O') ×ˢ {i},
      prod_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds hO') (mem_nhds_discrete.2 rfl), fun w hw hwO hw' => ?_⟩
    obtain ⟨i', hi'⟩ := (hGs w).1 hw
    have h1 := (hFs i' w).1 hi'
    rw [hGv i' w hi', hFv i' w h1] at hw'
    obtain rfl : i' = i := hw'.2
    exact h w h1 hwO hw'.1
  obtain ⟨X, _, hX, B, J, K, hJ, hK, hJi, hKi, hc, hg⟩ := exists_glue hGi ⟨⟨x₀, hs _ hx₀⟩, (hGs _).2 ⟨true, (hFs _ _).2 hx₀⟩⟩ hsep'
  have e₁ : ∀ x : U₁, k₁.symm (x : M) = x := fun x => k₁.left_inv (by simp [hk₁])
  have e₂ : ∀ y : U₂, k₂.symm (y : N) = y := fun y => k₂.left_inv (by simp [hk₂])
  refine ⟨X, inferInstance, hX, B, k₁.symm.trans J, fun i => (k₂.symm.trans (copyHom i)).trans K, ?_, fun i => ?_, hk₁i.symm.trans hJi,
    fun i => (hk₂i.symm.trans (isIso_copyHom _ i)).trans hKi, fun z => ?_, fun i x hx y hy => ?_, fun i i' y hy y' hy' h => ?_⟩
  · ext x; simp [hk₁, hJ, hU₁]
  · ext x; simp [hk₂, hK, hU₂, copyHom]
  · rcases hc z with ⟨x, rfl⟩ | ⟨⟨y, i⟩, rfl⟩
    · exact Or.inl ⟨x, x.2, congrArg J (e₁ x)⟩
    · exact Or.inr ⟨i, y, y.2, congrArg (fun n => K (n, i)) (e₂ y)⟩
  · have a1 : (k₁.symm.trans J) x = J ⟨x, hx⟩ := congrArg J (e₁ ⟨x, hx⟩)
    have a2 : ((k₂.symm.trans (copyHom i)).trans K) y = K (⟨y, hy⟩, i) := congrArg (fun n => K (n, i)) (e₂ ⟨y, hy⟩)
    rw [a1, a2, hg]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i', hi'⟩ := (hGs _).1 h1
      have h3 := (hFs i' _).1 hi'
      rw [hGv i' _ hi', hFv i' _ h3] at h2
      obtain rfl : i' = i := congrArg Prod.snd h2
      exact ⟨h3, congrArg (fun n => ((Prod.fst n : U₂) : N)) h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (hFs i ⟨x, hx⟩).2 h1
      refine ⟨(hGs _).2 ⟨i, h3⟩, ?_⟩
      rw [hGv i _ h3, hFv i _ h1]
      exact Prod.ext (Subtype.ext h2) rfl
  · have a2 : ((k₂.symm.trans (copyHom i)).trans K) y = K (⟨y, hy⟩, i) := congrArg (fun n => K (n, i)) (e₂ ⟨y, hy⟩)
    have a2' : ((k₂.symm.trans (copyHom i')).trans K) y' = K (⟨y', hy'⟩, i') := congrArg (fun n => K (n, i')) (e₂ ⟨y', hy'⟩)
    change ((k₂.symm.trans (copyHom i)).trans K) y = ((k₂.symm.trans (copyHom i')).trans K) y' at h
    rw [a2, a2'] at h
    exact congrArg Prod.snd (K.injOn (by rw [hK]; trivial) (by rw [hK]; trivial) h)

end Glue

end PartE

/-! ## 6. The capped surface: compact, connected, its parts -/

section PartF

section Cap

open GX.AnnulusIso PosposBothRegions

variable {M N X : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X] {A : SingularHSStructure M} {A' : SingularHSStructure N}

/-- **The picture of a surface with one past hyperbolic region `Hm`, one future one `Hp`, and de Sitter regions `T_i`** joining them along circles of photons, `Cm i` past and `Cp i` future. For `S̄₂` there are two regions `T_i`, for the suspension of a time-like circle there is one. -/
structure RingPicture {ι : Type} (A : SingularHSStructure M) (T Cm Cp : ι → Set M) (Hm Hp : Set M) : Prop where
  isOpen_T : ∀ i, IsOpen (T i)
  conn_T : ∀ i, IsConnected (T i)
  disj_T : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  hm : A.hypPart false = Hm
  hp : A.hypPart true = Hp
  ds : A.dsPart = ⋃ i, T i
  conn_Hm : IsConnected Hm
  conn_Hp : IsConnected Hp
  cl_T : ∀ i, closure (T i) = T i ∪ Cm i ∪ Cp i
  cl_Hm : closure Hm = Hm ∪ ⋃ i, Cm i
  cl_Hp : closure Hp = Hp ∪ ⋃ i, Cp i
  photons : A.photonPart = ⋃ i, (Cm i ∪ Cp i)
  ne_Cm : ∀ i, (Cm i).Nonempty
  ne_Cp : ∀ i, (Cp i).Nonempty
  disj_C : ∀ i j, Disjoint (Cm i) (Cp j)

namespace RingPicture

variable {ι : Type} {T Cm Cp : ι → Set M} {Hm Hp : Set M} (R : RingPicture A T Cm Cp Hm Hp)
include R

theorem T_sub (i : ι) : T i ⊆ A.dsPart := by rw [R.ds]; exact subset_iUnion _ i

theorem Cm_sub (i : ι) : Cm i ⊆ A.photonPart := by rw [R.photons]; exact subset_union_left.trans (subset_iUnion (fun i => Cm i ∪ Cp i) i)

theorem Cp_sub (i : ι) : Cp i ⊆ A.photonPart := by rw [R.photons]; exact subset_union_right.trans (subset_iUnion (fun i => Cm i ∪ Cp i) i)

theorem photon_notMem_T {z : M} (hz : z ∈ A.photonPart) (i : ι) : z ∉ T i := fun h => hz (Or.inr (R.T_sub i h))

theorem photon_notMem_Hm {z : M} (hz : z ∈ A.photonPart) : z ∉ Hm := fun h => hz (Or.inl (Or.inr (R.hm ▸ h)))

theorem photon_notMem_Hp {z : M} (hz : z ∈ A.photonPart) : z ∉ Hp := fun h => hz (Or.inl (Or.inl (R.hp ▸ h)))

theorem isOpen_Hm : IsOpen Hm := R.hm ▸ A.isOpen_hypPart false

theorem isOpen_Hp : IsOpen Hp := R.hp ▸ A.isOpen_hypPart true

theorem disj_Hm_Hp : Disjoint Hm Hp := by have := A.disjoint_hypPart; rw [R.hm, R.hp] at this; exact this.symm

theorem disj_Hm_T (i : ι) : Disjoint Hm (T i) := by
  have := A.disjoint_hypPart_dsPart false; rw [R.hm] at this; exact this.mono_right (R.T_sub i)

theorem disj_Hp_T (i : ι) : Disjoint Hp (T i) := by
  have := A.disjoint_hypPart_dsPart true; rw [R.hp] at this; exact this.mono_right (R.T_sub i)

theorem disj_cl : Disjoint (closure Hm) (closure Hp) := by
  rw [R.cl_Hm, R.cl_Hp, disjoint_left]
  rintro z (h | h) (h' | h')
  · exact disjoint_left.1 R.disj_Hm_Hp h h'
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h'; exact R.photon_notMem_Hm (R.Cp_sub j hj) h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h; exact R.photon_notMem_Hp (R.Cm_sub i hi) h'
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h; obtain ⟨j, hj⟩ := mem_iUnion.1 h'; exact disjoint_left.1 (R.disj_C i j) hi hj

theorem disj_clHp_T (i : ι) : Disjoint (closure Hp) (T i) := (R.disj_Hp_T i).closure_left (R.isOpen_T i)

theorem disj_clHm_T (i : ι) : Disjoint (closure Hm) (T i) := (R.disj_Hm_T i).closure_left (R.isOpen_T i)

theorem Cm_sub_cl (i : ι) : Cm i ⊆ closure Hm := by rw [R.cl_Hm]; exact (subset_iUnion Cm i).trans subset_union_right

theorem Cp_sub_cl (i : ι) : Cp i ⊆ closure Hp := by rw [R.cl_Hp]; exact (subset_iUnion Cp i).trans subset_union_right

/-- Every point is in `closure Hm`, in some `T_i`, or in `closure Hp`. -/
theorem cases (z : M) : z ∈ closure Hm ∨ (∃ i, z ∈ T i) ∨ z ∈ closure Hp := by
  rcases A.mem_parts z with h | h | h | h
  · exact Or.inr (Or.inr (subset_closure (R.hp ▸ h)))
  · exact Or.inl (subset_closure (R.hm ▸ h))
  · rw [R.ds] at h; exact Or.inr (Or.inl (mem_iUnion.1 h))
  · rw [R.photons] at h
    obtain ⟨i, h | h⟩ := mem_iUnion.1 h
    · exact Or.inl (R.Cm_sub_cl i h)
    · exact Or.inr (Or.inr (R.Cp_sub_cl i h))

end RingPicture

variable {T Cm Cp : Bool → Set M} {Hm Hp : Set M} {T' Cm' Cp' Hm' Hp' : Set N}

/-- **The data of the capping**: `A` with two regions `T_i`, `A'` with one, and isomorphisms `φ_i : closure T_i → closure T'` that send past circles to past circles. -/
structure CapData (A : SingularHSStructure M) (A' : SingularHSStructure N) (T Cm Cp : Bool → Set M) (Hm Hp : Set M) (T' Cm' Cp' Hm' Hp' : Set N)
    (φ : ∀ i, closure (T i) ≃ₜ closure T') : Prop where
  compactM : CompactSpace M
  compactN : CompactSpace N
  t2M : T2Space M
  t2N : T2Space N
  ringM : RingPicture A T Cm Cp Hm Hp
  ringN : RingPicture A' (fun _ : Unit => T') (fun _ => Cm') (fun _ => Cp') Hm' Hp'
  iso : ∀ i, IsAnnulusIso A A' (T i) (Cm i) (Cp i) T' Cm' Cp' (φ i)
  singT : ∀ i, T i ∩ A.sing = ∅
  singT' : T' ∩ A'.sing = ∅

/-- `Y = M ∖ closure Hp`, the part of `M` that is kept. -/
abbrev keep (Hp : Set M) : Set M := (closure Hp)ᶜ

variable {φ : ∀ i, closure (T i) ≃ₜ closure T'}

/-- **The capped surface exists**: `Φ_i` is `φ_i` on `T_i`. -/
theorem CapData.exists_capped (h : CapData A A' T Cm Cp Hm Hp T' Cm' Cp' Hm' Hp' φ) :
    ∃ Φ : Bool → OpenPartialHomeomorph M N, (∀ i, (Φ i).source = T i ∧ (Φ i).target = T' ∧ ∀ p : closure (T i), (p : M) ∈ T i → Φ i p = φ i p) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (B : SingularHSStructure X) (J : OpenPartialHomeomorph M X) (K : Bool → OpenPartialHomeomorph N X),
        IsCapped A A' (keep Hp) (keep Hm') Φ B J K := by
  haveI := h.t2M
  haveI := h.t2N
  have hM := h.ringM
  have hN := h.ringN
  choose Φ h1 h2 h3 h4 using fun i => (h.iso i).exists_isIso (hM.isOpen_T i) (hN.isOpen_T ()) (hM.conn_T i).nonempty (h.singT i) h.singT'
  refine ⟨Φ, fun i => ⟨h1 i, h2 i, h4 i⟩, LiteralSphere.exists_capped isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl h3 (fun i => ?_) (fun i => ?_) (fun i => ?_) ?_ fun i x hx hxT y hy hyT => ?_⟩
  · rw [h1]; exact (hM.conn_T i).nonempty
  · rw [h1]; exact fun z hz hz' => disjoint_left.1 (hM.disj_clHp_T i) hz' hz
  · rw [h2]; exact fun z hz hz' => disjoint_left.1 (hN.disj_clHm_T ()) hz' hz
  · rw [h1, h1]; exact hM.disj_T _ _ (by decide)
  · rw [h1] at hxT
    rw [h1]
    by_cases hxc : x ∈ closure (T i)
    · have hxm : x ∈ Cm i := by
        have := hxc; rw [hM.cl_T] at this
        rcases this with (h | h) | h
        exacts [(hxT h).elim, h, (hx (hM.Cp_sub_cl i h)).elim]
      have hm : (φ i ⟨x, hxc⟩ : N) ∈ Cm' := ((h.iso i).circle _).2 hxm
      have hne : (φ i ⟨x, hxc⟩ : N) ≠ y := fun he => hy (he ▸ hN.Cm_sub_cl () hm)
      obtain ⟨U, U', hU, hU', hxU, hyU, hd⟩ := t2_separation hne
      have hc : ContinuousAt (fun p => (φ i p : N)) ⟨x, hxc⟩ := (continuous_subtype_val.comp (φ i).continuous).continuousAt
      obtain ⟨O, hO, hOU⟩ := mem_nhds_subtype _ _ _ |>.1 (hc.preimage_mem_nhds (hU.mem_nhds hxU))
      refine ⟨O, hO, U', hU'.mem_nhds hyU, fun w hw hwO hwU => ?_⟩
      have h5 : (φ i ⟨w, subset_closure hw⟩ : N) ∈ U := hOU (a := ⟨w, subset_closure hw⟩) hwO
      rw [h4 i ⟨w, subset_closure hw⟩ hw] at hwU
      exact disjoint_left.1 hd h5 hwU
    · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds hxc, univ, univ_mem, fun w hw hw' => (hw' (subset_closure hw)).elim⟩

/-- **The capped surface**: the data, the maps `Φ_i`, and the glued surface. -/
structure Capped (A : SingularHSStructure M) (A' : SingularHSStructure N) (T Cm Cp : Bool → Set M) (Hm Hp : Set M) (T' Cm' Cp' Hm' Hp' : Set N)
    (φ : ∀ i, closure (T i) ≃ₜ closure T') (Φ : Bool → OpenPartialHomeomorph M N) (B : SingularHSStructure X) (J : OpenPartialHomeomorph M X) (K : Bool → OpenPartialHomeomorph N X) : Prop where
  data : CapData A A' T Cm Cp Hm Hp T' Cm' Cp' Hm' Hp' φ
  src : ∀ i, (Φ i).source = T i
  tgt : ∀ i, (Φ i).target = T'
  eq : ∀ i, ∀ p : closure (T i), (p : M) ∈ T i → Φ i p = φ i p
  t2 : T2Space X
  capped : IsCapped A A' (keep Hp) (keep Hm') Φ B J K

namespace Capped

variable {Φ : Bool → OpenPartialHomeomorph M N} {B : SingularHSStructure X} {J : OpenPartialHomeomorph M X} {K : Bool → OpenPartialHomeomorph N X}
  (h : Capped A A' T Cm Cp Hm Hp T' Cm' Cp' Hm' Hp' φ Φ B J K)
include h

theorem T_keep (i : Bool) : T i ⊆ keep Hp := fun _ hz hz' => disjoint_left.1 (h.data.ringM.disj_clHp_T i) hz' hz

theorem Hm_keep : closure Hm ⊆ keep Hp := fun _ hz hz' => disjoint_left.1 h.data.ringM.disj_cl hz hz'

theorem T'_keep : T' ⊆ keep Hm' := fun _ hz hz' => disjoint_left.1 (h.data.ringN.disj_clHm_T ()) hz' hz

theorem Hp'_keep : closure Hp' ⊆ keep Hm' := fun _ hz hz' => disjoint_left.1 h.data.ringN.disj_cl hz' hz

/-- On `T_i` the two embeddings agree through `Φ_i`. -/
theorem J_eq_K (i : Bool) {x : M} (hx : x ∈ T i) : J x = K i (Φ i x) :=
  (h.capped.glue i x (h.T_keep i hx) _ (h.T'_keep (by rw [← h.tgt i]; exact (Φ i).map_source (by rw [h.src]; exact hx)))).2 ⟨by rw [h.src]; exact hx, rfl⟩

theorem image_T (i : Bool) : J '' T i = K i '' T' := by
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Φ i x, by rw [← h.tgt i]; exact (Φ i).map_source (by rw [h.src]; exact hx), (h.J_eq_K i hx).symm⟩
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ (Φ i).target := by rw [h.tgt]; exact hy
    have hx : (Φ i).symm y ∈ T i := by rw [← h.src i]; exact (Φ i).map_target hy'
    exact ⟨_, hx, by rw [h.J_eq_K i hx, (Φ i).right_inv hy']⟩

/-- Every point of `X` is in `J (closure Hm)`, in some `J T_i`, or in some `K_i (closure Hp')`. -/
theorem cases (z : X) : (∃ x ∈ closure Hm, J x = z) ∨ (∃ i, z ∈ J '' T i) ∨ ∃ i, ∃ y ∈ closure Hp', K i y = z := by
  rcases h.capped.cover z with ⟨x, hx, rfl⟩ | ⟨i, y, hy, rfl⟩
  · rcases h.data.ringM.cases x with h1 | ⟨i, h1⟩ | h1
    · exact Or.inl ⟨x, h1, rfl⟩
    · exact Or.inr (Or.inl ⟨i, x, h1, rfl⟩)
    · exact (hx h1).elim
  · rcases h.data.ringN.cases y with h1 | ⟨-, h1⟩ | h1
    · exact (hy h1).elim
    · exact Or.inr (Or.inl ⟨i, by rw [h.image_T]; exact ⟨y, h1, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, y, h1, rfl⟩)

theorem contJ : ContinuousOn J (keep Hp) := by have := J.continuousOn; rwa [h.capped.source_J] at this

theorem contK (i : Bool) : ContinuousOn (K i) (keep Hm') := by have := (K i).continuousOn; rwa [h.capped.source_K] at this

/-- **`X` is compact.** -/
theorem compactSpace : CompactSpace X := by
  haveI := h.data.compactM
  haveI := h.data.compactN
  haveI := h.data.t2M
  haveI := h.t2
  have hM := h.data.ringM
  have hN := h.data.ringN
  have key : ∀ i, IsCompact (closure (J '' T i)) := fun i => by
    -- `closure T_i` is cut in two compact pieces, one off the future circle, the other off the past one
    set P : Set (closure (T i)) := {p | (p : M) ∈ closure Hp} with hP
    set Q : Set (closure (T i)) := {p | (φ i p : N) ∈ closure Hm'} with hQ
    have hPc : IsClosed P := isClosed_closure.preimage continuous_subtype_val
    have hQc : IsClosed Q := isClosed_closure.preimage (continuous_subtype_val.comp (φ i).continuous)
    haveI : CompactSpace (closure (T i)) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    have hd : Disjoint P Q := by
      rw [disjoint_left]; rintro p hp hq
      rcases (hM.cl_T i ▸ p.2 : (p : M) ∈ T i ∪ Cm i ∪ Cp i) with (h1 | h1) | h1
      · exact disjoint_left.1 (hM.disj_clHp_T i) hp h1
      · exact disjoint_left.1 hM.disj_cl (hM.Cm_sub_cl i h1) hp
      · have h2 : (φ i p : N) ∈ Cp' := ((h.data.iso i).circle' p).2 h1
        exact disjoint_left.1 hN.disj_cl hq (hN.Cp_sub_cl () h2)
    obtain ⟨U, V, hU, hV, hPU, hQV, hUV⟩ := normal_separation hPc hQc hd
    have c1 : IsCompact ((fun p : closure (T i) => J p) '' Uᶜ) := by
      refine hU.isClosed_compl.isCompact.image_of_continuousOn ?_
      exact h.contJ.comp continuous_subtype_val.continuousOn fun p hp hp' => hp (hPU hp')
    have c2 : IsCompact ((fun p : closure (T i) => K i (φ i p)) '' Vᶜ) := by
      refine hV.isClosed_compl.isCompact.image_of_continuousOn ?_
      exact (h.contK i).comp (continuous_subtype_val.comp (φ i).continuous).continuousOn fun p hp hp' => hp (hQV hp')
    refine (c1.union c2).of_isClosed_subset isClosed_closure (closure_minimal ?_ (c1.union c2).isClosed)
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxU : (⟨x, subset_closure hx⟩ : closure (T i)) ∈ U
    · refine Or.inr ⟨⟨x, subset_closure hx⟩, fun hxV => disjoint_left.1 hUV hxU hxV, ?_⟩
      show K i (φ i _) = _
      rw [← h.eq i _ hx, ← h.J_eq_K i hx]
    · exact Or.inl ⟨_, hxU, rfl⟩
  have c0 : IsCompact (J '' closure Hm) := isClosed_closure.isCompact.image_of_continuousOn (h.contJ.mono h.Hm_keep)
  have c1 : ∀ i, IsCompact (K i '' closure Hp') := fun i => isClosed_closure.isCompact.image_of_continuousOn ((h.contK i).mono h.Hp'_keep)
  refine ⟨(c0.union (((key true).union (key false)).union ((c1 true).union (c1 false)))).of_isClosed_subset isClosed_univ fun z _ => ?_⟩
  rcases h.cases z with ⟨x, hx, rfl⟩ | ⟨i, hz⟩ | ⟨i, y, hy, rfl⟩
  · exact Or.inl ⟨x, hx, rfl⟩
  · cases i
    exacts [Or.inr (Or.inl (Or.inr (subset_closure hz))), Or.inr (Or.inl (Or.inl (subset_closure hz)))]
  · cases i
    exacts [Or.inr (Or.inr (Or.inr ⟨y, hy, rfl⟩)), Or.inr (Or.inr (Or.inl ⟨y, hy, rfl⟩))]

/-- A continuous image of a closure is in the closure of the image, for `J` on `Y`. -/
theorem J_mem_closure {S : Set M} {x : M} (hx : x ∈ keep Hp) (hxS : x ∈ closure S) (hS : S ⊆ keep Hp) : J x ∈ closure (J '' S) :=
  ((h.contJ x hx).mono hS).mem_closure_image hxS

theorem K_mem_closure (i : Bool) {S : Set N} {x : N} (hx : x ∈ keep Hm') (hxS : x ∈ closure S) (hS : S ⊆ keep Hm') : K i x ∈ closure (K i '' S) :=
  ((h.contK i x hx).mono hS).mem_closure_image hxS

/-- **`X` is connected.** -/
theorem connectedSpace : ConnectedSpace X := by
  have hM := h.data.ringM
  have hN := h.data.ringN
  have a0 : IsPreconnected (closure (J '' Hm)) := (hM.conn_Hm.image _ (h.contJ.mono (subset_closure.trans h.Hm_keep))).isPreconnected.closure
  have aT : ∀ i, IsPreconnected (closure (J '' T i)) := fun i => ((hM.conn_T i).image _ (h.contJ.mono (h.T_keep i))).isPreconnected.closure
  have aH : ∀ i, IsPreconnected (closure (K i '' Hp')) := fun i => (hN.conn_Hp.image _ ((h.contK i).mono (subset_closure.trans h.Hp'_keep))).isPreconnected.closure
  have b : ∀ i, IsPreconnected (closure (J '' Hm) ∪ (closure (J '' T i) ∪ closure (K i '' Hp'))) := fun i => by
    obtain ⟨y, hy⟩ := hN.ne_Cp ()
    obtain ⟨x, hx⟩ := hM.ne_Cm i
    have hyk := h.Hp'_keep (hN.Cp_sub_cl () hy)
    have hxk := h.Hm_keep (hM.Cm_sub_cl i hx)
    have c1 : K i y ∈ closure (J '' T i) := by
      rw [h.image_T]; exact h.K_mem_closure i hyk (by rw [hN.cl_T ()]; exact Or.inr hy) h.T'_keep
    have c2 : K i y ∈ closure (K i '' Hp') := h.K_mem_closure i hyk (hN.Cp_sub_cl () hy) (subset_closure.trans h.Hp'_keep)
    have c3 : J x ∈ closure (J '' T i) := h.J_mem_closure hxk (by rw [hM.cl_T i]; exact Or.inl (Or.inr hx)) (h.T_keep i)
    have c4 : J x ∈ closure (J '' Hm) := h.J_mem_closure hxk (hM.Cm_sub_cl i hx) (subset_closure.trans h.Hm_keep)
    exact a0.union _ c4 (Or.inl c3) ((aT i).union _ c1 c2 (aH i))
  obtain ⟨x, hx⟩ := hM.conn_Hm.nonempty
  have hx' : J x ∈ closure (J '' Hm) := subset_closure ⟨x, hx, rfl⟩
  have c := IsPreconnected.union (J x) (s := closure (J '' Hm) ∪ _) (t := closure (J '' Hm) ∪ _) (Or.inl hx') (Or.inl hx') (b true) (b false)
  refine connectedSpace_iff_univ.2 ⟨⟨J x, trivial⟩, ?_⟩
  convert c using 1
  refine (eq_univ_of_forall fun z => ?_).symm
  rcases h.cases z with ⟨x, hx, rfl⟩ | ⟨i, hz⟩ | ⟨i, y, hy, rfl⟩
  · exact Or.inl (Or.inl (h.J_mem_closure (h.Hm_keep hx) hx (subset_closure.trans h.Hm_keep)))
  · cases i
    exacts [Or.inr (Or.inr (Or.inl (subset_closure hz))), Or.inl (Or.inr (Or.inl (subset_closure hz)))]
  · have := h.K_mem_closure i (h.Hp'_keep hy) hy (subset_closure.trans h.Hp'_keep)
    cases i
    exacts [Or.inr (Or.inr (Or.inr this)), Or.inl (Or.inr (Or.inr this))]

end Capped

end Cap

end PartF

/-! ## 7. The capped surface: its regions, its singular points, its causality, its sign -/

section PartG

section Parts

open GX.AnnulusIso PosposBothRegions GX.ConeRecut

/-- The components of the disjoint union of two connected open sets. -/
theorem components_two {X : Type*} [TopologicalSpace X] {P U V : Set X} (hP : P = U ∪ V) (hoU : IsOpen U) (hoV : IsOpen V) (hd : Disjoint U V) (hcU : IsConnected U) (hcV : IsConnected V) :
    {W | ∃ x ∈ P, W = connectedComponentIn P x} = {U, V} ∧ U ≠ V := by
  subst hP
  have hcompU : ∀ x ∈ U, connectedComponentIn (U ∪ V) x = U := fun x hx => by
    rw [connectedComponentIn_union_open_left hoU hoV hd hx, hcU.isPreconnected.connectedComponentIn hx]
  have hcompV : ∀ x ∈ V, connectedComponentIn (U ∪ V) x = V := fun x hx => by
    rw [union_comm, connectedComponentIn_union_open_left hoV hoU hd.symm hx, hcV.isPreconnected.connectedComponentIn hx]
  refine ⟨?_, fun h => ?_⟩
  · ext W
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      exacts [Or.inl (hcompU x hx), Or.inr (hcompV x hx)]
    · rintro (rfl | rfl)
      · obtain ⟨x, hx⟩ := hcU.nonempty
        exact ⟨x, Or.inl hx, (hcompU x hx).symm⟩
      · obtain ⟨x, hx⟩ := hcV.nonempty
        exact ⟨x, Or.inr hx, (hcompV x hx).symm⟩
  · obtain ⟨x, hx⟩ := hcU.nonempty
    exact disjoint_left.1 hd hx (h ▸ hx)

theorem components_one {X : Type*} [TopologicalSpace X] {P : Set X} (hc : IsConnected P) : {W | ∃ x ∈ P, W = connectedComponentIn P x} = {P} := by
  ext W
  simp only [mem_setOf_eq, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hc.isPreconnected.connectedComponentIn hx
  · rintro rfl
    obtain ⟨x, hx⟩ := hc.nonempty
    exact ⟨x, hx, (hc.isPreconnected.connectedComponentIn hx).symm⟩

variable {M N X : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X] {A : SingularHSStructure M} {A' : SingularHSStructure N}

theorem hypPart_iff_of_isIso {φ : OpenPartialHomeomorph M X} {B : SingularHSStructure X} (hφ : A.IsIso B φ) {z : M} (hz : z ∈ φ.source) (b : Bool) :
    φ z ∈ B.hypPart b ↔ z ∈ A.hypPart b :=
  or_congr (regPiece_iff_of_isIso hφ hz _) (singPiece_iff_of_isIso hφ hz _)

theorem dsPart_iff_of_isIso {φ : OpenPartialHomeomorph M X} {B : SingularHSStructure X} (hφ : A.IsIso B φ) {z : M} (hz : z ∈ φ.source) :
    φ z ∈ B.dsPart ↔ z ∈ A.dsPart :=
  or_congr (regPiece_iff_of_isIso hφ hz _) (singPiece_iff_of_isIso hφ hz _)

variable {T Cm Cp : Bool → Set M} {Hm Hp : Set M} {T' Cm' Cp' Hm' Hp' : Set N} {φ : ∀ i, closure (T i) ≃ₜ closure T'}
  {Φ : Bool → OpenPartialHomeomorph M N} {B : SingularHSStructure X} {J : OpenPartialHomeomorph M X} {K : Bool → OpenPartialHomeomorph N X}

namespace Capped

variable (h : Capped A A' T Cm Cp Hm Hp T' Cm' Cp' Hm' Hp' φ Φ B J K)
include h

theorem J_src {x : M} (hx : x ∈ keep Hp) : x ∈ J.source := by rw [h.capped.source_J]; exact hx

theorem K_src (i : Bool) {y : N} (hy : y ∈ keep Hm') : y ∈ (K i).source := by rw [h.capped.source_K]; exact hy

theorem cover (z : X) : (∃ x ∈ keep Hp, J x = z) ∨ ∃ i, ∃ y ∈ keep Hm', K i y = z := h.capped.cover z

/-- **The past hyperbolic part** is `J Hm`. -/
theorem hypPart_false : B.hypPart false = J '' Hm := by
  ext z
  constructor
  · intro hz
    rcases h.cover z with ⟨x, hx, rfl⟩ | ⟨i, y, hy, rfl⟩
    · rw [hypPart_iff_of_isIso h.capped.iso_J (h.J_src hx), h.data.ringM.hm] at hz
      exact ⟨x, hz, rfl⟩
    · rw [hypPart_iff_of_isIso (h.capped.iso_K i) (h.K_src i hy), h.data.ringN.hm] at hz
      exact (hy (subset_closure hz)).elim
  · rintro ⟨x, hx, rfl⟩
    rw [hypPart_iff_of_isIso h.capped.iso_J (h.J_src (h.Hm_keep (subset_closure hx))), h.data.ringM.hm]
    exact hx

/-- **The future hyperbolic part** is the union of the two `K_i Hp'`. -/
theorem hypPart_true : B.hypPart true = K true '' Hp' ∪ K false '' Hp' := by
  have key : ∀ i, K i '' Hp' ⊆ B.hypPart true := by
    rintro i _ ⟨y, hy, rfl⟩
    rw [hypPart_iff_of_isIso (h.capped.iso_K i) (h.K_src i (h.Hp'_keep (subset_closure hy))), h.data.ringN.hp]
    exact hy
  refine Subset.antisymm (fun z hz => ?_) (union_subset (key _) (key _))
  rcases h.cover z with ⟨x, hx, rfl⟩ | ⟨i, y, hy, rfl⟩
  · rw [hypPart_iff_of_isIso h.capped.iso_J (h.J_src hx), h.data.ringM.hp] at hz
    exact (hx (subset_closure hz)).elim
  · rw [hypPart_iff_of_isIso (h.capped.iso_K i) (h.K_src i hy), h.data.ringN.hp] at hz
    cases i
    exacts [Or.inr ⟨y, hz, rfl⟩, Or.inl ⟨y, hz, rfl⟩]

/-- **The de Sitter part** is the union of the two `J T_i`. -/
theorem dsPart : B.dsPart = J '' T true ∪ J '' T false := by
  have key : ∀ i, J '' T i ⊆ B.dsPart := by
    rintro i _ ⟨x, hx, rfl⟩
    rw [dsPart_iff_of_isIso h.capped.iso_J (h.J_src (h.T_keep i hx))]
    exact h.data.ringM.T_sub i hx
  refine Subset.antisymm (fun z hz => ?_) (union_subset (key _) (key _))
  rcases h.cases z with ⟨x, hx, rfl⟩ | ⟨i, hz'⟩ | ⟨i, y, hy, rfl⟩
  · rw [dsPart_iff_of_isIso h.capped.iso_J (h.J_src (h.Hm_keep hx)), h.data.ringM.ds] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    cases i
    exacts [Or.inr ⟨x, hi, rfl⟩, Or.inl ⟨x, hi, rfl⟩]
  · cases i
    exacts [Or.inr hz', Or.inl hz']
  · rw [dsPart_iff_of_isIso (h.capped.iso_K i) (h.K_src i (h.Hp'_keep hy)), h.data.ringN.ds] at hz
    obtain ⟨-, hi⟩ := mem_iUnion.1 hz
    have : K i y ∈ J '' T i := by rw [h.image_T]; exact ⟨y, hi, rfl⟩
    cases i
    exacts [Or.inr this, Or.inl this]

theorem isOpen_JT (i : Bool) : IsOpen (J '' T i) := J.isOpen_image_of_subset_source (h.data.ringM.isOpen_T i) fun _ hx => h.J_src (h.T_keep i hx)

theorem isOpen_KHp (i : Bool) : IsOpen (K i '' Hp') := (K i).isOpen_image_of_subset_source h.data.ringN.isOpen_Hp fun _ hy => h.K_src i (h.Hp'_keep (subset_closure hy))

theorem disj_JT : Disjoint (J '' T true) (J '' T false) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
  have := J.injOn (h.J_src (h.T_keep _ hx')) (h.J_src (h.T_keep _ hx)) he
  exact disjoint_left.1 (h.data.ringM.disj_T true false (by decide)) hx (this ▸ hx')

theorem disj_KHp : Disjoint (K true '' Hp') (K false '' Hp') := by
  rw [disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  have := h.capped.disj _ _ _ (h.Hp'_keep (subset_closure hy')) _ (h.Hp'_keep (subset_closure hy)) he
  cases this

/-- **The regions of `X`**: one past hyperbolic region, **two future ones**, two de Sitter regions. -/
theorem regions : B.hypRegions false = {J '' Hm} ∧ (B.hypRegions true = {K true '' Hp', K false '' Hp'} ∧ K true '' Hp' ≠ K false '' Hp') ∧
    B.dsRegions = {J '' T true, J '' T false} ∧ J '' T true ≠ J '' T false := by
  have hM := h.data.ringM
  have hN := h.data.ringN
  have c0 : IsConnected (J '' Hm) := hM.conn_Hm.image _ (h.contJ.mono (subset_closure.trans h.Hm_keep))
  have cT : ∀ i, IsConnected (J '' T i) := fun i => (hM.conn_T i).image _ (h.contJ.mono (h.T_keep i))
  have cH : ∀ i, IsConnected (K i '' Hp') := fun i => hN.conn_Hp.image _ ((h.contK i).mono (subset_closure.trans h.Hp'_keep))
  refine ⟨?_, components_two h.hypPart_true (h.isOpen_KHp _) (h.isOpen_KHp _) h.disj_KHp (cH _) (cH _), components_two h.dsPart (h.isOpen_JT _) (h.isOpen_JT _) h.disj_JT (cT _) (cT _)⟩
  have : B.hypRegions false = {W | ∃ x ∈ J '' Hm, W = connectedComponentIn (J '' Hm) x} := by rw [← h.hypPart_false]; rfl
  rw [this]; exact components_one c0

/-- **The singular points of `X`** are those of `closure Hm` and those of `closure Hp'`, twice. -/
theorem sing_cases {z : X} (hz : z ∈ B.sing) : (∃ x ∈ closure Hm, x ∈ A.sing ∧ J x = z) ∨ ∃ i, ∃ y ∈ closure Hp', y ∈ A'.sing ∧ K i y = z := by
  rcases h.cases z with ⟨x, hx, rfl⟩ | ⟨i, x, hx, rfl⟩ | ⟨i, y, hy, rfl⟩
  · exact Or.inl ⟨x, hx, (h.capped.iso_J.1 x (h.J_src (h.Hm_keep hx))).1 hz, rfl⟩
  · have := (h.capped.iso_J.1 x (h.J_src (h.T_keep i hx))).1 hz
    exact (h.data.singT i ▸ (⟨hx, this⟩ : x ∈ T i ∩ A.sing) : x ∈ (∅ : Set M)).elim
  · exact Or.inr ⟨i, y, hy, ((h.capped.iso_K i).1 y (h.K_src i (h.Hp'_keep hy))).1 hz, rfl⟩

/-- **`X` is a singular HS-surface.** -/
theorem isSingularHSSurface (hA : IsSingularHSSurface M A) (hA' : IsSingularHSSurface N A') : IsSingularHSSurface X B := by
  have loc : ∀ {S : Type} [TopologicalSpace S] {D : SingularHSStructure S} {ψ : OpenPartialHomeomorph S X} (hψ : D.IsIso B ψ) (hD : IsSingularHSSurface S D) {x : S} (hx : x ∈ ψ.source),
      (∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), ψ x ∈ e.source) ∧ (ψ x ∈ B.sing → (∃ U ∈ 𝓝 (ψ x), U ∩ B.sing = {ψ x}) ∧
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph X (BiSusp L)), ψ x ∈ φ.source ∧ B.IsIso Δ.suspStructure φ) := by
    intro S _ D ψ hψ hD x hx
    have hψx := ψ.map_source hx
    refine ⟨?_, fun hs => ⟨?_, ?_⟩⟩
    · obtain ⟨e, he⟩ := hD.1.exists_chart x
      refine ⟨ψ.symm.trans e, ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hψx, by show ψ.symm (ψ x) ∈ e.source; rw [ψ.left_inv hx]; exact he⟩
    · have hxs := (hψ.1 x hx).1 hs
      haveI := hD.2.1
      obtain ⟨U, hU, hUs⟩ := (discreteTopology_subtype_iff'.1 hD.2.1) x hxs
      refine ⟨ψ '' (U ∩ ψ.source), (ψ.isOpen_image_of_subset_source (hU.inter ψ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨(hUs ▸ rfl : x ∈ U ∩ D.sing).1, hx⟩, rfl⟩, ?_⟩
      ext z; constructor
      · rintro ⟨⟨u, ⟨hu, hu'⟩, rfl⟩, huz⟩
        have : u ∈ U ∩ D.sing := ⟨hu, (hψ.1 u hu').1 huz⟩
        rw [hUs] at this
        rw [show u = x from this]; rfl
      · rintro rfl
        exact ⟨⟨x, ⟨(hUs ▸ rfl : x ∈ U ∩ D.sing).1, hx⟩, rfl⟩, hs⟩
    · obtain ⟨L, _, C, Δ, φ, hφx, hφ⟩ := hD.2.2 x ((hψ.1 x hx).1 hs)
      refine ⟨L, _, C, Δ, ψ.symm.trans φ, ?_, hψ.symm.trans hφ⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hψx, by show ψ.symm (ψ x) ∈ φ.source; rw [ψ.left_inv hx]; exact hφx⟩
  have all : ∀ z : X, (∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), z ∈ e.source) ∧ (z ∈ B.sing → (∃ U ∈ 𝓝 z, U ∩ B.sing = {z}) ∧
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph X (BiSusp L)), z ∈ φ.source ∧ B.IsIso Δ.suspStructure φ) := fun z => by
    rcases h.cover z with ⟨x, hx, rfl⟩ | ⟨i, y, hy, rfl⟩
    · exact loc h.capped.iso_J hA (h.J_src hx)
    · exact loc (h.capped.iso_K i) hA' (h.K_src i hy)
  refine ⟨⟨h.t2, fun z => (all z).1⟩, ?_, fun z hz => ((all z).2 hz).2⟩
  refine discreteTopology_subtype_iff'.2 fun z hz => ?_
  obtain ⟨⟨U, hU, he⟩, -⟩ := (all z).2 hz
  obtain ⟨V, hVU, hV, hzV⟩ := mem_nhds_iff.1 hU
  refine ⟨V, hV, Subset.antisymm (fun u hu => he ▸ (⟨hVU hu.1, hu.2⟩ : u ∈ U ∩ B.sing)) ?_⟩
  rintro _ rfl; exact ⟨hzV, hz⟩

/-- **`X` is causal if `A` and `A'` are**: a closed causal curve stays in one of the two de Sitter regions, where `J` pulls it back to `A`. -/
theorem isCausal (hA : A.IsCausal) (hA' : A'.IsCausal) : B.IsCausal := by
  constructor
  · intro z hz
    rintro ⟨L, _, C, hC, hC'⟩
    rcases h.sing_cases hz with ⟨x, hx, hxs, rfl⟩ | ⟨i, y, hy, hys, rfl⟩
    · exact hA.1 x hxs ⟨L, _, C, (isApexLink_iff_of_isIso h.capped.iso_J (h.J_src (h.Hm_keep hx)) C).1 hC, hC'⟩
    · exact hA'.1 y hys ⟨L, _, C, (isApexLink_iff_of_isIso (h.capped.iso_K i) (h.K_src i (h.Hp'_keep hy)) C).1 hC, hC'⟩
  · rintro ⟨γ, hγ⟩
    have key : ∀ i, (∀ s, γ s ∈ J '' T i) → False := fun i hi => by
      obtain ⟨p, hp⟩ := (h.data.ringM.conn_T i).nonempty
      let U : Opens M := ⟨T i, h.data.ringM.isOpen_T i⟩
      have hU : Nonempty U := ⟨⟨p, hp⟩⟩
      have h1 := (A.isIso_restrictTo U hU).trans h.capped.iso_J
      have h2 : ((U.openPartialHomeomorphSubtypeCoe hU).trans J).source = univ := by
        ext x; simp only [OpenPartialHomeomorph.trans_source, Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter, mem_preimage, mem_univ, iff_true]
        exact h.J_src (h.T_keep i x.2)
      have h3 := PosposCausal.isClosedCausalCurve_symm_comp h1 h2 hγ fun s => by
        obtain ⟨x, hx, he⟩ := hi s
        have := ((U.openPartialHomeomorphSubtypeCoe hU).trans J).map_source (x := ⟨x, hx⟩) (by rw [h2]; trivial)
        rw [← he]; exact this
      exact hA.2 ⟨_, PosposCausal.isClosedCausalCurve_val h3⟩
    refine (PosposBothCausal.ccc_mem_or_of_cover (h.isOpen_JT true) (h.isOpen_JT false) h.disj_JT (fun e he p hp hd => ?_) hγ).elim (key _) (key _)
    rw [← h.dsPart]
    exact Or.inl ⟨e, he, hp, hd⟩

/-- **The sign**: `X` is positive in the literal reading if every singular point of `closure Hm` and of `closure Hp'` is. -/
theorem isPositive (hA : ∀ x ∈ closure Hm, x ∈ A.sing → A.IsPositiveAt x) (hA' : ∀ y ∈ closure Hp', y ∈ A'.sing → A'.IsPositiveAt y) : B.IsPositive := by
  intro z hz
  rcases h.sing_cases hz with ⟨x, hx, hxs, rfl⟩ | ⟨i, y, hy, hys, rfl⟩
  · obtain ⟨L, _, C, hC, hp⟩ := hA x hx hxs
    exact ⟨L, _, C, (isApexLink_iff_of_isIso h.capped.iso_J (h.J_src (h.Hm_keep hx)) C).2 hC, hp⟩
  · obtain ⟨L, _, C, hC, hp⟩ := hA' y hy hys
    exact ⟨L, _, C, (isApexLink_iff_of_isIso (h.capped.iso_K i) (h.K_src i (h.Hp'_keep hy)) C).2 hC, hp⟩

theorem isPositiveGlueAt {x : M} (hx : x ∈ closure Hm) (hB : B.IsPositiveGlueAt (J x)) : A.IsPositiveGlueAt x := by
  obtain ⟨L, _, C, hC, hp⟩ := hB
  exact ⟨L, _, C, (isApexLink_iff_of_isIso h.capped.iso_J (h.J_src (h.Hm_keep hx)) C).1 hC, hp⟩

end Capped

end Parts

end PartG

/-! ## 8. The capped double -/

section PartH

section Concrete

open GX.AnnulusIso GX.DeSitterSide GX.RegionGraph PosposBothAssembly PhotonSides

variable {M : Type} [TopologicalSpace M] {A : SingularHSStructure M}

theorem subset_of_regions {P V : Set M} (hP : {W | ∃ x ∈ P, W = connectedComponentIn P x} = {V}) : P = V := by
  apply Subset.antisymm
  · intro x hx
    have : connectedComponentIn P x ∈ ({V} : Set (Set M)) := hP ▸ ⟨x, hx, rfl⟩
    rw [← mem_singleton_iff.1 this]; exact mem_connectedComponentIn hx
  · have : V ∈ {W | ∃ x ∈ P, W = connectedComponentIn P x} := hP ▸ rfl
    obtain ⟨x, -, rfl⟩ := this
    exact connectedComponentIn_subset _ _

/-- **The picture from the regions and the circles**: de Sitter regions `T_i`, one hyperbolic region of each sign, and circles `C i b` of sign `b` along which `T_i` is adjacent to it, which are all the photons. -/
theorem ring_of {ι : Type} {T : ι → Set M} {C : ι → Bool → Set M} {H : Bool → Set M} (hds : A.dsRegions = range T) (hinj : Function.Injective T)
    (hH : ∀ b, A.hypRegions b = {H b}) (hy : ∀ i b, Hyps A (T i) (C i b) b) (hadj : ∀ i b, IsAdjacentAlong A (T i) (H b) (C i b))
    (hph : A.photonPart = ⋃ i, (C i false ∪ C i true)) (hne : Nonempty ι) : RingPicture A T (fun i => C i false) (fun i => C i true) (H false) (H true) := by
  obtain ⟨i₀⟩ := id hne
  have hA := (hy i₀ true).surface
  haveI := hA.1.t2Space
  have hTm : ∀ i, T i ∈ A.dsRegions := fun i => hds ▸ mem_range_self i
  have hHm : ∀ b, H b ∈ A.hypRegions b := fun b => by rw [hH]; rfl
  have hS : ∀ i b, Sides A (C i b) b (T i) (H b) := fun i b => sides_of_isAdjacentAlong hA (hy i b).degrees (hTm i) (hHm b) (hadj i b)
  have hP : ∀ b, A.hypPart b = H b := fun b => subset_of_regions (hH b)
  have hCne : ∀ i b, (C i b).Nonempty := fun i b => by
    obtain ⟨x, hx, he⟩ := (hadj i b).component
    exact ⟨x, he ▸ mem_connectedComponentIn hx⟩
  have hCph : ∀ i b, C i b ⊆ A.photonPart := fun i b => by
    obtain ⟨x, hx, he⟩ := (hadj i b).component
    rw [he]; exact connectedComponentIn_subset _ _
  have hdsP : A.dsPart = ⋃ i, T i := by
    apply Subset.antisymm
    · intro x hx
      have : connectedComponentIn A.dsPart x ∈ A.dsRegions := ⟨x, hx, rfl⟩
      rw [hds] at this
      obtain ⟨i, hi⟩ := this
      exact mem_iUnion.2 ⟨i, by rw [hi]; exact mem_connectedComponentIn hx⟩
    · refine iUnion_subset fun i => ?_
      obtain ⟨x, -, he⟩ := hTm i
      rw [he]; exact connectedComponentIn_subset _ _
  have hclH : ∀ b, closure (H b) = H b ∪ ⋃ i, C i b := fun b => by
    apply Subset.antisymm
    · intro z hz
      by_cases hzP : z ∈ A.photonPart
      · rw [hph] at hzP
        obtain ⟨i, hi⟩ := mem_iUnion.1 hzP
        have key : ∀ b', z ∈ C i b' → z ∈ ⋃ i, C i b := fun b' h' => by
          have := ((hS i b').hyp_unique b (H b) (hHm b) ⟨z, h', hz⟩).1
          subst this; exact mem_iUnion.2 ⟨i, h'⟩
        exact Or.inr (hi.elim (key _) (key _))
      · refine Or.inl ?_
        have hoH : ∀ b', IsOpen (H b') := fun b' => hP b' ▸ A.isOpen_hypPart b'
        have key : ∀ b', z ∈ A.hypPart b' → z ∈ H b := fun b' h' => by
          rw [hP] at h'
          by_cases hb : b' = b
          · subst hb; exact h'
          · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (hoH b') h'
            have hd := A.disjoint_hypPart
            rw [hP, hP] at hd
            cases b <;> cases b'
            exacts [(hb rfl).elim, (disjoint_left.1 hd hw hw').elim, (disjoint_left.1 hd hw' hw).elim, (hb rfl).elim]
        rcases A.mem_parts z with h' | h' | h' | h'
        · exact key _ h'
        · exact key _ h'
        · obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ A.isOpen_dsPart h'
          exact (disjoint_left.1 (A.disjoint_hypPart_dsPart b) (hP b ▸ hw') hw).elim
        · exact (hzP h').elim
    · exact union_subset subset_closure (iUnion_subset fun i => (hS i b).closure_hyp)
  exact {
    isOpen_T := fun i => hA.isOpen_of_mem_dsRegions (hTm i)
    conn_T := fun i => A.isConnected_of_mem_dsRegions (hTm i)
    disj_T := fun i j hij => by
      rw [disjoint_left]; intro x hx hx'
      obtain ⟨y, hy, he⟩ := hTm i
      obtain ⟨y', hy', he'⟩ := hTm j
      refine hij (hinj ?_)
      rw [he] at hx ⊢; rw [he'] at hx' ⊢
      exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
    hm := hP false
    hp := hP true
    ds := hdsP
    conn_Hm := A.isConnected_of_mem_hypRegions (hHm false)
    conn_Hp := A.isConnected_of_mem_hypRegions (hHm true)
    cl_T := fun i => by
      obtain ⟨f, E, D, hP, hD, hf⟩ := exists_hasSideHolonomy (hy i false)
      obtain ⟨E₁, Ψ, hP₁, hΨ⟩ := AnnulusNormalForm.exists_form (hy i false) (hy i true) hP hf
      exact hΨ.closure_eq hP.cover.surjective hP₁.cover.surjective (bijective_of_two (hy i false) (hy i true) hP).2
    cl_Hm := hclH false
    cl_Hp := hclH true
    photons := hph
    ne_Cm := fun i => hCne i false
    ne_Cp := fun i => hCne i true
    disj_C := fun i j => by
      rw [disjoint_left]; intro x hx hx'
      exact Bool.false_ne_true (bdPart_sign_unique (hCph i false hx) ((hS i false).sign hx) ((hS j true).sign hx')) }

/-- **The picture of a causally regular sphere with time-like singular points.** -/
theorem ring_of_picture {T Hm Hp Cm Cp : Set M} (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) :
    RingPicture A (fun _ : Unit => T) (fun _ => Cm) (fun _ => Cp) Hm Hp := by
  obtain ⟨h1, h2, -, -⟩ := hA.annulus hP
  refine ring_of (ι := Unit) (T := fun _ => T) (C := fun _ b => cond b Cp Cm) (H := fun b => cond b Hp Hm) ?_ (fun _ _ _ => rfl) (fun b => ?_) (fun _ b => ?_) (fun _ b => ?_) ?_ inferInstance
  · rw [hP.ds, range_const]
  · cases b; exacts [hP.past, hP.future]
  · cases b; exacts [h1, h2]
  · cases b; exacts [hP.adj_past, hP.adj_future]
  · rw [hP.photons, iUnion_const]; rfl

section Double

open PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU} {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ}
  {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}

/-- **The picture of `S̄₂`.** -/
theorem ring_double (h : Assembled D hζ l Ψ) (hl : l < -Real.tanh (ζ / 4)) :
    RingPicture (Sbar D hζ) (dsReg Ψ) (fun i => circOf Ψ i false) (fun i => circOf Ψ i true) ((Sbar D hζ).hypPart false) ((Sbar D hζ).hypPart true) := by
  refine ring_of (C := circOf Ψ) (H := (Sbar D hζ).hypPart) ?_ ?_ (fun b => (h.hypRegions_eq b).1) (hyps_dsReg h hl) (fun i b => ?_) ?_ inferInstance
  · rw [h.dsRegions_eq]
    ext W; simp only [mem_insert_iff, mem_singleton_iff, mem_range, Bool.exists_bool]
    constructor
    · rintro (rfl | rfl)
      exacts [Or.inr rfl, Or.inl rfl]
    · rintro (rfl | rfl)
      exacts [Or.inr rfl, Or.inl rfl]
  · intro i j hij
    cases i <;> cases j
    exacts [rfl, (h.ds_ne hij.symm).elim, (h.ds_ne hij).elim, rfl]
  · cases i
    exacts [(h.adjacent b).2.2.1, (h.adjacent b).1]
  · have hs := (adjacent_spec h.isFullIso (c := decide (l < 0)) (n := 2) h.hasType).2
    rw [hs]
    ext z; simp only [mem_union, mem_iUnion, Bool.exists_bool, circOf, cond_true, cond_false]
    tauto

/-- **The model `Σ_θ`**: the suspension of a circle of cone angle `θ` over a future time-like point. -/
theorem exists_model {θ : ℝ} (hθ : 0 < θ) : ∃ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L') (Δ : C'.DevData) (T' Hm' Hp' Cm' Cp' : Set (BiSusp L')),
    C'.pt ∈ HS.piece 2 .hypPlus ∧ C'.coneAngle = θ ∧ IsRegularSphere Δ.suspStructure ∧ Thierry.RegularPicture Δ.suspStructure T' Hm' Hp' Cm' Cp' := by
  obtain ⟨L', _, C', h5, h6, -⟩ := exists_elliptic_coneAngle (p := HS.pole 2) (minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus) hθ
  obtain ⟨Δ⟩ := C'.nonempty_devData
  have hp : C'.pt ∈ HS.piece 2 .hypPlus := h5 ▸ HS.pole_mem_hypPlus
  have hB := isRegularSphere_susp Δ hp
  obtain ⟨T', Hm', Hp', Cm', Cp', hP⟩ := hB.exists_picture
  exact ⟨L', _, C', Δ, T', Hm', Hp', Cm', Cp', hp, h6, hB, hP⟩

/-- **(B) The closures of `T₁` and of `T₂` are isomorphic to that of the de Sitter region of `Σ_θ`**, past circle to past circle, `θ = θ(ζ, λ)`. -/
theorem exists_iso_model (h : Assembled D hζ l Ψ) (h1 : -(Real.tanh (ζ / 4))⁻¹ < l) (h2 : l < -Real.tanh (ζ / 4)) {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'} (Δ : C'.DevData)
    {T' Hm' Hp' Cm' Cp' : Set (BiSusp L')} (hp : C'.pt ∈ HS.piece 2 .hypPlus) (hC : C'.coneAngle = coneθ ζ l) (hP : Thierry.RegularPicture Δ.suspStructure T' Hm' Hp' Cm' Cp') (i : Bool) :
    ∃ φ : closure (dsReg Ψ i) ≃ₜ closure T', IsAnnulusIso (Sbar D hζ) Δ.suspStructure (dsReg Ψ i) (circOf Ψ i false) (circOf Ψ i true) T' Cm' Cp' φ := by
  obtain ⟨k1, k2, -, -⟩ := (isRegularSphere_susp Δ hp).annulus hP
  exact exists_iso_susp (hyps_dsReg h h2 i false) (hyps_dsReg h h2 i true) (isEllipticOfAngle_dsReg h h1 h2 i false) Δ (minkQ_lt_zero_of_mem_hypPiece (b := true) hp) hC k1 k2

/-- **The data of the capping of `S̄₂`.** -/
theorem capData (h : Assembled D hζ l Ψ) (h2 : l < -Real.tanh (ζ / 4)) {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'} (Δ : C'.DevData)
    {T' Hm' Hp' Cm' Cp' : Set (BiSusp L')} (hp : C'.pt ∈ HS.piece 2 .hypPlus) (hP : Thierry.RegularPicture Δ.suspStructure T' Hm' Hp' Cm' Cp')
    {φ : ∀ i, closure (dsReg Ψ i) ≃ₜ closure T'} (hφ : ∀ i, IsAnnulusIso (Sbar D hζ) Δ.suspStructure (dsReg Ψ i) (circOf Ψ i false) (circOf Ψ i true) T' Cm' Cp' (φ i)) :
    CapData (Sbar D hζ) Δ.suspStructure (dsReg Ψ) (fun i => circOf Ψ i false) (fun i => circOf Ψ i true) ((Sbar D hζ).hypPart false) ((Sbar D hζ).hypPart true) T' Cm' Cp' Hm' Hp' φ := by
  have hB := isRegularSphere_susp Δ hp
  obtain ⟨k1, -, k3, -⟩ := hB.annulus hP
  exact ⟨h.compactSpace, k1.compact, h.t2Space, hB.surface.1.t2Space, ring_double h h2, ring_of_picture hB hP, hφ, dsReg_disjoint_sing h,
    eq_empty_of_subset_empty fun x hx => k3 ▸ (⟨subset_closure hx.1, hx.2⟩ : x ∈ closure T' ∩ _)⟩

end Double

end Concrete

end PartH

/-! ## 9. A sphere from an annulus and two discs -/

section PartI

section Sphere

variable {X S S' : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace S] [TopologicalSpace S']

/-- **A sphere from polar coordinates**: `F` is constant on the two ends, and injective otherwise. -/
theorem sphere_of_polar (ψ : S ≃ₜ Circle) {F : S → ℝ → X} (hF : Continuous fun p : S × Icc (0 : ℝ) Real.pi => F p.1 p.2)
    (h0 : ∀ s s', F s 0 = F s' 0) (hπ : ∀ s s', F s Real.pi = F s' Real.pi)
    (hinj : ∀ s s' (t t' : Icc (0 : ℝ) Real.pi), F s t = F s' t' → t = t' ∧ ((0 : ℝ) < t → (t : ℝ) < Real.pi → s = s')) (hsur : ∀ x, ∃ s, ∃ t : Icc (0 : ℝ) Real.pi, F s t = x) : Nonempty (X ≃ₜ Sph2) := by
  haveI := HyphypNonPositive.compactSpace_biSusp ψ
  let G : BiSusp S → X := BiSusp.lift F h0 hπ
  have hG : Continuous G := BiSusp.continuous_lift _ _ hF
  have hb : Function.Bijective G := by
    constructor
    · intro x y hxy
      obtain ⟨s, t, rfl⟩ := BiSusp.mk_surjective x
      obtain ⟨s', t', rfl⟩ := BiSusp.mk_surjective y
      obtain ⟨rfl, h⟩ := hinj s s' t t' hxy
      by_cases h1 : (0 : ℝ) < t
      · by_cases h2 : (t : ℝ) < Real.pi
        · rw [h h1 h2]
        · have : (t : ℝ) = Real.pi := le_antisymm t.2.2 (not_lt.1 h2)
          exact Quotient.sound (Or.inr (Or.inr ⟨this, this⟩))
      · have : (t : ℝ) = 0 := le_antisymm (not_lt.1 h1) t.2.1
        exact Quotient.sound (Or.inr (Or.inl ⟨this, this⟩))
    · intro x
      obtain ⟨s, t, h⟩ := hsur x
      exact ⟨BiSusp.mk s t, h⟩
  exact ⟨(hG.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hb)).symm.trans (BiSusp.homeomorphSph2 ψ)⟩

/-- The end `v_i` of the annulus on which the `i`-th disc is glued. -/
def endv (i : Bool) : ℝ := cond i 1 0

theorem endv_mem (i : Bool) : endv i ∈ Icc (0 : ℝ) 1 := by cases i <;> simp [endv]

/-- **An annulus `e` and two discs `a_i` glued along its two boundary circles make a sphere.** -/
theorem sphere_of_three (ψ : S ≃ₜ Circle) [CompactSpace S'] [Nonempty S'] {a : Bool → S' × ℝ → X} {e : S × ℝ → X} (ha : ∀ i, Continuous (a i)) (he : Continuous e)
    (a0 : ∀ i y y', a i (y, 0) = a i (y', 0)) (ainj : ∀ i y y', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, a i (y, u) = a i (y', u') → u = u' ∧ (u ≠ 0 → y = y'))
    (einj : ∀ z z', ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, e (z, v) = e (z', v') → z = z' ∧ v = v')
    (adis : ∀ y y', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, a true (y, u) ≠ a false (y', u'))
    (meet : ∀ i y z, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, a i (y, u) = e (z, v) → u = 1 ∧ v = endv i)
    (bd : ∀ i z, ∃ y, a i (y, 1) = e (z, endv i)) (bd' : ∀ i y, ∃ z, e (z, endv i) = a i (y, 1))
    (cov : ∀ x, (∃ i y, ∃ u ∈ Icc (0 : ℝ) 1, a i (y, u) = x) ∨ ∃ z, ∃ v ∈ Icc (0 : ℝ) 1, e (z, v) = x) : Nonempty (X ≃ₜ Sph2) := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  choose g hg using bd
  have hemb : ∀ i, IsClosedEmbedding fun y => a i (y, 1) := fun i =>
    ((ha i).comp (Continuous.prodMk_left 1)).isClosedEmbedding fun y y' h => (ainj i y y' 1 h1m 1 h1m h).2 one_ne_zero
  have hgc : ∀ i, Continuous (g i) := fun i => by
    rw [(hemb i).isInducing.continuous_iff]
    have : (fun y => a i (y, 1)) ∘ g i = fun z => e (z, endv i) := funext (hg i)
    rw [this]; exact he.comp (Continuous.prodMk_left _)
  have hginj : ∀ i, Function.Injective (g i) := fun i z z' h => by
    have : e (z, endv i) = e (z', endv i) := by rw [← hg, ← hg, h]
    exact (einj _ _ _ (endv_mem i) _ (endv_mem i) this).1
  have hgs : ∀ i y, ∃ z, g i z = y := fun i y => by
    obtain ⟨z, hz⟩ := bd' i y
    exact ⟨z, (hemb i).injective (by show a i (g i z, 1) = a i (y, 1); rw [hg, hz])⟩
  have hpi := Real.pi_pos
  set c : ℝ := 3 / Real.pi with hc
  have hcp : 0 < c := by positivity
  have hcπ : c * Real.pi = 3 := by rw [hc]; field_simp
  -- the map, in the coordinate `r = 3 t / π ∈ [0, 3]`
  let P : S × ℝ → X := fun p => if p.2 ≤ 1 then a false (g false p.1, p.2) else if p.2 ≤ 2 then e (p.1, p.2 - 1) else a true (g true p.1, 3 - p.2)
  have hP : Continuous P := by
    refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_) continuous_snd continuous_const ?_
    · exact (ha false).comp (((hgc false).comp continuous_fst).prodMk continuous_snd)
    · exact he.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    · exact (ha true).comp (((hgc true).comp continuous_fst).prodMk (continuous_const.sub continuous_snd))
    · rintro ⟨z, r⟩ (h : r = 2)
      simp only [h]
      rw [show (2 : ℝ) - 1 = endv true by norm_num [endv], show (3 : ℝ) - 2 = 1 by norm_num]
      exact (hg true z).symm
    · rintro ⟨z, r⟩ (h : r = 1)
      simp only [h]
      rw [if_pos (by norm_num), show (1 : ℝ) - 1 = endv false by norm_num [endv]]
      exact hg false z
  have P1 : ∀ z r, r ≤ 1 → P (z, r) = a false (g false z, r) := fun z r h => if_pos h
  have P2 : ∀ z r, 1 ≤ r → r ≤ 2 → P (z, r) = e (z, r - 1) := fun z r h h' => by
    rcases h.eq_or_lt with h1 | h1
    · rw [← h1, P1 z 1 le_rfl, show (1 : ℝ) - 1 = endv false by norm_num [endv]]; exact hg false z
    · show (if r ≤ 1 then _ else if r ≤ 2 then _ else _) = _
      rw [if_neg (not_le.2 h1), if_pos h']
  have P3 : ∀ z r, 2 ≤ r → P (z, r) = a true (g true z, 3 - r) := fun z r h => by
    rcases h.eq_or_lt with h1 | h1
    · rw [← h1, P2 z 2 (by norm_num) le_rfl, show (2 : ℝ) - 1 = endv true by norm_num [endv], show (3 : ℝ) - 2 = 1 by norm_num]; exact (hg true z).symm
    · show (if r ≤ 1 then _ else if r ≤ 2 then _ else _) = _
      rw [if_neg (by linarith), if_neg (not_le.2 h1)]
  have key : ∀ z z' r r', r ∈ Icc (0 : ℝ) 3 → r' ∈ Icc (0 : ℝ) 3 → r ≤ r' → P (z, r) = P (z', r') → r = r' ∧ (0 < r → r < 3 → z = z') := by
    intro z z' r r' hr hr' hle h
    rcases le_total r 1 with h1 | h1
    · rw [P1 z r h1] at h
      rcases le_total r' 1 with h1' | h1'
      · rw [P1 z' r' h1'] at h
        obtain ⟨h2, h3⟩ := ainj _ _ _ r ⟨hr.1, h1⟩ r' ⟨hr'.1, h1'⟩ h
        exact ⟨h2, fun h4 _ => hginj _ (h3 h4.ne')⟩
      rcases le_total r' 2 with h2' | h2'
      · rw [P2 z' r' h1' h2'] at h
        obtain ⟨h2, h3⟩ := meet _ _ _ r ⟨hr.1, h1⟩ (r' - 1) ⟨by linarith, by linarith⟩ h
        have h3' : r' - 1 = 0 := h3
        have e1 : r' = 1 := by linarith
        subst h2; subst e1
        refine ⟨rfl, fun _ _ => ?_⟩
        rw [hg] at h
        exact (einj _ _ _ (endv_mem _) _ ⟨by linarith, by linarith⟩ h).1
      · rw [P3 z' r' h2'] at h
        exact (adis _ _ (3 - r') ⟨by linarith [hr'.2], by linarith⟩ r ⟨hr.1, h1⟩ h.symm).elim
    rcases le_total r 2 with h2 | h2
    · rw [P2 z r h1 h2] at h
      rcases le_total r' 2 with h2' | h2'
      · rw [P2 z' r' (h1.trans hle) h2'] at h
        obtain ⟨h3, h4⟩ := einj _ _ (r - 1) ⟨by linarith, by linarith⟩ (r' - 1) ⟨by linarith, by linarith⟩ h
        exact ⟨by linarith, fun _ _ => h3⟩
      · rw [P3 z' r' h2'] at h
        obtain ⟨h3, h4⟩ := meet _ _ _ (3 - r') ⟨by linarith [hr'.2], by linarith⟩ (r - 1) ⟨by linarith, by linarith⟩ h.symm
        have h4' : r - 1 = 1 := h4
        have e1 : r = 2 := by linarith
        have e2 : r' = 2 := by linarith
        subst e1; subst e2
        refine ⟨rfl, fun _ _ => ?_⟩
        rw [show (3 : ℝ) - 2 = 1 by norm_num, hg] at h
        exact (einj _ _ _ ⟨by norm_num, by norm_num⟩ _ (endv_mem _) h).1
    · rw [P3 z r h2, P3 z' r' (h2.trans hle)] at h
      obtain ⟨h3, h4⟩ := ainj _ _ _ (3 - r) ⟨by linarith [hr.2], by linarith⟩ (3 - r') ⟨by linarith [hr'.2], by linarith⟩ h
      exact ⟨by linarith, fun _ h5 => hginj _ (h4 (by linarith))⟩
  have hr : ∀ t : Icc (0 : ℝ) Real.pi, c * t ∈ Icc (0 : ℝ) 3 := fun t => ⟨mul_nonneg hcp.le t.2.1, by rw [← hcπ]; exact mul_le_mul_of_nonneg_left t.2.2 hcp.le⟩
  refine sphere_of_polar ψ (F := fun z t => P (z, c * t)) (hP.comp (continuous_fst.prodMk (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))) (fun s s' => ?_) (fun s s' => ?_)
    (fun s s' t t' h => ?_) fun x => ?_
  · simp only [mul_zero]
    rw [P1 _ _ zero_le_one, P1 _ _ zero_le_one]; exact a0 _ _ _
  · simp only [hcπ]
    rw [P3 _ _ (by norm_num), P3 _ _ (by norm_num), sub_self]; exact a0 _ _ _
  · have fin : ∀ s s' (t t' : Icc (0 : ℝ) Real.pi), (t : ℝ) ≤ t' → P (s, c * t) = P (s', c * t') → t = t' ∧ ((0 : ℝ) < t → (t : ℝ) < Real.pi → s = s') := fun s s' t t' hle h => by
      obtain ⟨h1, h2⟩ := key s s' _ _ (hr t) (hr t') (mul_le_mul_of_nonneg_left hle hcp.le) h
      exact ⟨Subtype.ext (mul_left_cancel₀ hcp.ne' h1), fun h3 h4 => h2 (mul_pos hcp h3) (by rw [← hcπ]; exact mul_lt_mul_of_pos_left h4 hcp)⟩
    rcases le_total (t : ℝ) t' with hle | hle
    · exact fin s s' t t' hle h
    · obtain ⟨h1, h2⟩ := fin s' s t' t hle h.symm
      subst h1
      exact ⟨rfl, fun h3 h4 => (h2 h3 h4).symm⟩
  · have back : ∀ z r, r ∈ Icc (0 : ℝ) 3 → P (z, r) = x → ∃ s, ∃ t : Icc (0 : ℝ) Real.pi, P (s, c * t) = x := fun z r hr h => by
      refine ⟨z, ⟨r / c, div_nonneg hr.1 hcp.le, by rw [div_le_iff₀ hcp, mul_comm, hcπ]; exact hr.2⟩, ?_⟩
      show P (z, c * (r / c)) = x
      rw [mul_div_cancel₀ _ hcp.ne']; exact h
    rcases cov x with ⟨i, y, u, hu, h⟩ | ⟨z, v, hv, h⟩
    · obtain ⟨z, rfl⟩ := hgs i y
      cases i
      · exact back z u ⟨hu.1, by linarith [hu.2]⟩ (by rw [P1 _ _ hu.2]; exact h)
      · exact back z (3 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by rw [P3 _ _ (by linarith [hu.2]), sub_sub_cancel]; exact h)
    · exact back z (v + 1) ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by rw [P2 _ _ (by linarith [hv.1]) (by linarith [hv.2]), add_sub_cancel_right]; exact h)

end Sphere

end PartI

/-! ## 10. The closed disc `Σ_θ ∖ Hm'` in polar coordinates -/

section PartJ

section Disc

open GX.AnnulusIso GX.DeSitterSide GX.RegionGraph PosposBothAssembly PhotonSides
open GX.AnnulusFullTurn (acot acot_mem)

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {T Hm Hp Cm Cp : Set (BiSusp L)}

/-- **The past circle and the past region on the half-lines** from `p̄`: `[σ, t]` is on `Cm` for `t = τ(σ)` only, and in `Hm` for `t > τ(σ)` only; `τ` is continuous. -/
theorem exists_radius_past (hp : C.pt ∈ HS.piece 2 .hypPlus) (hP : Thierry.RegularPicture Δ.suspStructure T Hm Hp Cm Cp) :
    ∃ τ : L → ℝ, Continuous τ ∧ (∀ σ, τ σ ∈ Ioo 0 Real.pi) ∧ (∀ σ (t : Icc (0 : ℝ) Real.pi), BiSusp.mk σ t ∈ Cm ↔ (t : ℝ) = τ σ) ∧
      ∀ σ (t : Icc (0 : ℝ) Real.pi), BiSusp.mk σ t ∈ Hm ↔ τ σ < t := by
  haveI := C.nonempty
  have hq := minkQ_lt_zero_of_mem_hypPiece (b := true) hp
  have hB := isRegularSphere_susp Δ hp
  haveI := hB.surface.1.t2Space
  obtain ⟨h1, h2, -, -⟩ := hB.annulus hP
  have hR := ring_of_picture hB hP
  obtain ⟨F⟩ := exists_tFrame hq
  set A := Δ.suspStructure with hA
  have hns := HyphypRegular.photon_regular Δ hq.ne
  have hcot : Continuous (phCot Δ F false) := ((continuous_const.mul (Δ.continuous_cz_vlift F).norm).sub (F.continuous_ta.comp Δ.continuous_vlift)).div_const _
  have hper : ∀ s, phCot Δ F false (s + 1) = phCot Δ F false s := fun s => by
    obtain ⟨u, hu, hrot⟩ := F.exists_rot Δ.hol
    rw [phCot, phCot, Δ.vlift_add_one, (hrot _).1, (hrot _).2, norm_mul, hu, one_mul]
  obtain ⟨cL, hcL, hcE⟩ := Δ.periodic.exists_descend hcot hper
  have hreg : ∀ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), (t : ℝ) ∈ Ioo 0 Real.pi → (BiSusp.mk (Δ.E s) t ∈ A.regPiece (bdPiece false) ↔ (t : ℝ) = acot (phCot Δ F false s)) := fun s t ht => by
    rw [← arcPt_mem_bdPiece_iff Δ F ht]
    have hsing : BiSusp.mk (Δ.E s) t ∉ A.sing := by
      show _ ∉ BiSusp.poles L
      rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]; exact ht
    have key : ∀ e ∈ A.atlas, BiSusp.mk (Δ.E s) t ∈ e.source → (e (BiSusp.mk (Δ.E s) t) ∈ HS.piece 2 (bdPiece false) ↔ arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 (bdPiece false)) := fun e he hqe => by
      obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he (ŝ := fun _ => s) continuous_const (τ := fun _ => t) ht.1 ht.2 hqe
      rw [hg.self_of_nhds, HS.smul_mem_piece_iff]
    constructor
    · rintro ⟨e, he, hqe, h1⟩
      exact (key e he hqe).1 h1
    · intro h1
      obtain ⟨e, he, hqe⟩ := A.exists_chart hsing
      exact ⟨e, he, hqe, (key e he hqe).2 h1⟩
  -- the circle `Cm` is made of the photons of `∂ℍ²₋`
  have hCm : ∀ z, z ∈ Cm ↔ z ∈ A.regPiece (bdPiece false) := fun z => by
    constructor
    · intro hz
      have hz' : z ∈ A.photonPart := by rw [hP.photons]; exact Or.inl hz
      exact (h1.photon.2 hz).resolve_right fun h => hns z hz' (A.singPiece_subset_sing _ h)
    · intro hz
      have hz' : z ∈ A.photonPart := AnnulusFullTurn.mem_photonPart_of_regPiece hz
      have h3 := hz'
      rw [hP.photons] at h3
      refine h3.resolve_right fun h => ?_
      exact Bool.false_ne_true (bdPart_sign_unique hz' (Or.inl hz) (h2.photon.2 h))
  have hpoles : ∀ z ∈ Cm, 0 < BiSusp.ht z ∧ BiSusp.ht z < Real.pi := fun z hz => by
    rw [← BiSusp.notMem_poles_iff]
    exact hns z (by rw [hP.photons]; exact Or.inl hz)
  have hC : ∀ σ (t : Icc (0 : ℝ) Real.pi), BiSusp.mk σ t ∈ Cm ↔ (t : ℝ) = acot (cL σ) := fun σ t => by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    rw [hcE]
    constructor
    · intro h
      have ht := hpoles _ h
      rw [BiSusp.ht_mk] at ht
      exact (hreg s t ht).1 ((hCm _).1 h)
    · intro h
      exact (hCm _).2 ((hreg s t (by rw [h]; exact acot_mem _)).2 h)
  have hfr : ∀ z ∈ closure Hm, z ∉ Hm → z ∈ Cm := fun z hz hz' => by
    rw [hR.cl_Hm] at hz
    obtain ⟨-, h⟩ := mem_iUnion.1 (hz.resolve_left hz')
    exact h
  -- the two poles
  have hN : ∀ σ, BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩ ∈ Hp := fun σ => by
    rw [← hR.hp, show BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩ = BiSusp.north L from BiSusp.eq_north_of_ht (BiSusp.ht_mk _ _)]
    exact Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
  have hS : ∀ σ, BiSusp.mk σ ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ ∈ Hm := fun σ => by
    rw [← hR.hm, show BiSusp.mk σ ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ = BiSusp.south L from BiSusp.eq_south_of_ht (BiSusp.ht_mk _ _)]
    refine Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, ?_⟩
    show -C.pt ∈ HS.piece 2 .hypMinus
    exact HS.neg_mem_hypMinus_iff.2 hp
  have hray : ∀ σ : L, Continuous fun t : ℝ => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le t) := fun σ => by
    have h3 : Continuous fun t : ℝ => ((σ, projIcc 0 Real.pi Real.pi_pos.le t) : L × Icc (0 : ℝ) Real.pi) := continuous_const.prodMk continuous_projIcc
    exact BiSusp.continuous_mk'.comp h3
  refine ⟨fun σ => acot (cL σ), continuous_const.sub (Real.continuous_arctan.comp hcL), fun σ => acot_mem _, hC, fun σ t => ?_⟩
  -- a segment of the ray off `Cm` is in `Hm` or off `closure Hm`
  have seg : ∀ I : Set ℝ, IsPreconnected I → I ⊆ Icc 0 Real.pi → acot (cL σ) ∉ I → (fun t : ℝ => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le t)) '' I ⊆ Hm ∨
      (fun t : ℝ => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le t)) '' I ⊆ (closure Hm)ᶜ := fun I hI hIs hIc => by
    refine (hI.image _ (hray σ).continuousOn).subset_or_subset hR.isOpen_Hm isClosed_closure.isOpen_compl (disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)) ?_
    rintro _ ⟨r, hr, rfl⟩
    by_contra hcon
    simp only [mem_union, not_or, mem_compl_iff, not_not] at hcon
    have := (hC _ _).1 (hfr _ hcon.2 hcon.1)
    rw [projIcc_of_mem _ (hIs hr)] at this
    exact hIc (by have h' : r = acot (cL σ) := this; rwa [← h'])
  have hv : ∀ t : Icc (0 : ℝ) Real.pi, projIcc 0 Real.pi Real.pi_pos.le (t : ℝ) = t := fun t => projIcc_val _ t
  constructor
  · intro ht
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · have := (hC σ t).2 h
      exact hR.photon_notMem_Hm (hR.Cm_sub () this) ht
    · rcases seg (Icc 0 t) isPreconnected_Icc (fun x hx => ⟨hx.1, hx.2.trans t.2.2⟩) (fun hx => absurd hx.2 (not_le.2 h)) with h3 | h3
      · have h4 := h3 ⟨0, ⟨le_rfl, t.2.1⟩, rfl⟩
        have h5 := hN σ
        have e0 : projIcc 0 Real.pi Real.pi_pos.le (0 : ℝ) = ⟨0, le_rfl, Real.pi_pos.le⟩ := hv ⟨0, le_rfl, Real.pi_pos.le⟩
        simp only [e0] at h4
        exact disjoint_left.1 hR.disj_Hm_Hp h4 h5
      · have h4 := h3 ⟨t, ⟨t.2.1, le_rfl⟩, rfl⟩
        simp only [hv] at h4
        exact h4 (subset_closure ht)
  · intro h
    rcases seg (Icc t Real.pi) isPreconnected_Icc (fun x hx => ⟨t.2.1.trans hx.1, hx.2⟩) (fun hx => absurd hx.1 (not_le.2 h)) with h3 | h3
    · have h4 := h3 ⟨t, ⟨le_rfl, t.2.2⟩, rfl⟩
      simp only [hv] at h4
      exact h4
    · have h4 := h3 ⟨Real.pi, ⟨t.2.2, le_rfl⟩, rfl⟩
      have e0 : projIcc 0 Real.pi Real.pi_pos.le Real.pi = ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ := hv ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
      simp only [e0] at h4
      exact (h4 (subset_closure (hS σ))).elim

end Disc

/-! ## 11. The capped surface is a sphere -/

section Assemble

variable {M N X : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X] {A : SingularHSStructure M} {A' : SingularHSStructure N}
  {T Cm Cp : Bool → Set M} {Hm Hp : Set M} {T' Cm' Cp' Hm' Hp' : Set N} {φ : ∀ i, closure (T i) ≃ₜ closure T'}
  {Φ : Bool → OpenPartialHomeomorph M N} {B : SingularHSStructure X} {J : OpenPartialHomeomorph M X} {K : Bool → OpenPartialHomeomorph N X}

/-- **The closed disc `N ∖ Hm'` attached to `X`**: `K_i` off the past circle, `J ∘ φ_i⁻¹` on it. -/
theorem Capped.exists_attach (h : Capped A A' T Cm Cp Hm Hp T' Cm' Cp' Hm' Hp' φ Φ B J K) (i : Bool) :
    ∃ κ : N → X, ContinuousOn κ Hm'ᶜ ∧ (∀ y ∈ keep Hm', κ y = K i y) ∧ ∀ p : closure (T i), (p : M) ∈ Cm i → κ (φ i p) = J p := by
  classical
  have hM := h.data.ringM
  have hN := h.data.ringN
  have hcl : ∀ y ∈ Cm', y ∈ closure T' := fun y hy => by rw [hN.cl_T ()]; exact Or.inl (Or.inr hy)
  let κ : N → X := fun y => if hy : y ∈ Cm' then J ((φ i).symm ⟨y, hcl y hy⟩) else K i y
  have k1 : ∀ y ∈ keep Hm', κ y = K i y := fun y hy => dif_neg fun hy' => hy (hN.Cm_sub_cl () hy')
  have hψ : ∀ y (hy : y ∈ Cm'), (((φ i).symm ⟨y, hcl y hy⟩ : closure (T i)) : M) ∈ Cm i := fun y hy => by
    rw [← (h.data.iso i).circle, Homeomorph.apply_symm_apply]; exact hy
  -- near the past circle, `κ` is `J ∘ φ_i⁻¹`
  have k2 : ∀ y (hy : y ∈ closure T'), y ∉ Cp' → κ y = J ((φ i).symm ⟨y, hy⟩) := fun y hy hyp => by
    by_cases hc : y ∈ Cm'
    · exact dif_pos hc
    · have hyT : y ∈ T' := by
        have := hy; rw [hN.cl_T ()] at this
        exact (this.resolve_right hyp).resolve_right hc
      set p := (φ i).symm ⟨y, hy⟩ with hp
      have hφp : φ i p = ⟨y, hy⟩ := (φ i).apply_symm_apply _
      have hpT : (p : M) ∈ T i := by rw [← (h.data.iso i).region, hφp]; exact hyT
      rw [show κ y = K i y from dif_neg hc, h.J_eq_K i hpT, h.eq i p hpT, hφp]
  refine ⟨κ, fun y hy => ?_, k1, fun p hp => ?_⟩
  · by_cases hc : y ∈ Cm'
    · have hyn : y ∉ closure Hp' := fun h' => disjoint_left.1 hN.disj_cl (hN.Cm_sub_cl () hc) h'
      have hyp : ∀ z, z ∉ closure Hp' → z ∉ Cp' := fun z hz hz' => hz (hN.Cp_sub_cl () hz')
      have hnear : ∀ᶠ z in 𝓝[Hm'ᶜ] y, z ∈ closure T' ∧ z ∉ closure Hp' := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hyn)] with z hz hz'
        refine ⟨?_, hz'⟩
        rcases hN.cases z with h1 | ⟨-, h1⟩ | h1
        · rw [hN.cl_Hm] at h1
          obtain ⟨-, h2⟩ := mem_iUnion.1 (h1.resolve_left hz)
          exact hcl z h2
        · exact subset_closure h1
        · exact (hz' h1).elim
      have hyk : ((φ i).symm ⟨y, hcl y hc⟩ : M) ∈ keep Hp := h.Hm_keep (hM.Cm_sub_cl i (hψ y hc))
      -- continuity within `closure T'`
      have c1 : ContinuousWithinAt κ (closure T' ∩ (closure Hp')ᶜ) y := by
        have hJ : ContinuousAt J ((φ i).symm ⟨y, hcl y hc⟩ : M) := J.continuousAt (h.J_src hyk)
        have c2 : ContinuousAt (fun z : closure T' => J ((φ i).symm z)) ⟨y, hcl y hc⟩ :=
          ContinuousAt.comp (f := fun z : closure T' => (((φ i).symm z : closure (T i)) : M)) hJ (continuous_subtype_val.comp (φ i).symm.continuous).continuousAt
        have c3 : ContinuousWithinAt κ (closure T' ∩ (closure Hp')ᶜ) y := by
          rw [ContinuousWithinAt, k2 y (hcl y hc) (hyp y hyn)]
          intro U hU
          obtain ⟨O, hO, hOU⟩ := mem_nhds_subtype _ _ _ |>.1 (c2 hU)
          show ∀ᶠ z in 𝓝[closure T' ∩ (closure Hp')ᶜ] y, κ z ∈ U
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with z hz hzO
          rw [k2 z hz.1 (hyp z hz.2)]
          exact hOU (a := ⟨z, hz.1⟩) hzO
        exact c3
      refine c1.mono_of_mem_nhdsWithin ?_
      exact hnear
    · have hyk : y ∈ keep Hm' := fun h' => by
        rw [hN.cl_Hm] at h'
        obtain ⟨-, h2⟩ := mem_iUnion.1 (h'.resolve_left hy)
        exact hc h2
      refine (((K i).continuousAt (h.K_src i hyk)).congr ?_).continuousWithinAt
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyk] with z hz
      exact (k1 z hz).symm
  · have hc : (φ i p : N) ∈ Cm' := ((h.data.iso i).circle p).2 hp
    rw [show κ (φ i p) = J ((φ i).symm ⟨φ i p, hcl _ hc⟩) from dif_pos hc]
    congr 2
    exact (φ i).symm_apply_apply p

/-- **The capped surface is a sphere**, if `closure Hm` is an annulus with the circles `Cm i` as ends. -/
theorem Capped.sphere {L S : Type} [TopologicalSpace L] [TopologicalSpace S] {C : GammaLinkCircle L} {Δ : C.DevData} {T' Cm' Cp' Hm' Hp' : Set (BiSusp L)}
    {φ : ∀ i, closure (T i) ≃ₜ closure T'} {Φ : Bool → OpenPartialHomeomorph M (BiSusp L)} {K : Bool → OpenPartialHomeomorph (BiSusp L) X}
    (h : Capped A Δ.suspStructure T Cm Cp Hm Hp T' Cm' Cp' Hm' Hp' φ Φ B J K) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hP : Thierry.RegularPicture Δ.suspStructure T' Hm' Hp' Cm' Cp')
    (ψ : S ≃ₜ Circle) {e : S × ℝ → M} (he : Continuous e) (hm : ∀ z, ∀ v ∈ Icc (0 : ℝ) 1, e (z, v) ∈ closure Hm) (hs : ∀ x ∈ closure Hm, ∃ z, ∃ v ∈ Icc (0 : ℝ) 1, e (z, v) = x)
    (hinj : ∀ z z', ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, e (z, v) = e (z', v') → z = z' ∧ v = v')
    (hC : ∀ i z, ∀ v ∈ Icc (0 : ℝ) 1, e (z, v) ∈ Cm i ↔ v = endv i) : Nonempty (X ≃ₜ Sph2) := by
  haveI := h.t2
  haveI := C.nonempty
  haveI : CompactSpace L := (Classical.choice C.isCircle : L ≃ₜ Circle).symm.compactSpace
  have hM := h.data.ringM
  have hN := h.data.ringN
  obtain ⟨τ, hτ, hτm, hτC, hτH⟩ := exists_radius_past Δ hp hP
  choose κ k1 k2 k3 using h.exists_attach
  -- the disc `Σ_θ ∖ Hm'`, in coordinates
  let cl : ℝ → ℝ := fun u => projIcc 0 1 zero_le_one u
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclm : ∀ u, cl u ∈ Icc (0 : ℝ) 1 := fun u => (projIcc 0 1 zero_le_one u).2
  have hcle : ∀ u ∈ Icc (0 : ℝ) 1, cl u = u := fun u hu => congrArg Subtype.val (projIcc_of_mem zero_le_one hu)
  have hmem : ∀ (y : L) u, cl u * τ y ∈ Icc (0 : ℝ) Real.pi := fun y u =>
    ⟨mul_nonneg (hclm u).1 (hτm y).1.le, (mul_le_of_le_one_left (hτm y).1.le (hclm u).2).trans (hτm y).2.le⟩
  let ρ : L × ℝ → BiSusp L := fun q => BiSusp.mk q.1 ⟨cl q.2 * τ q.1, hmem q.1 q.2⟩
  have hρc : Continuous ρ := BiSusp.continuous_mk'.comp (f := fun q : L × ℝ => (q.1, (⟨cl q.2 * τ q.1, hmem q.1 q.2⟩ : Icc (0 : ℝ) Real.pi)))
    (continuous_fst.prodMk (((hclc.comp continuous_snd).mul (hτ.comp continuous_fst)).subtype_mk _))
  have hρm : ∀ q, ρ q ∈ Hm'ᶜ := fun q hq => by
    have := (hτH _ _).1 hq
    exact absurd (mul_le_of_le_one_left (hτm q.1).1.le (hclm q.2).2) (not_le.2 this)
  have hρC : ∀ y, ∀ u ∈ Icc (0 : ℝ) 1, ρ (y, u) ∈ Cm' ↔ u = 1 := fun y u hu => by
    show BiSusp.mk y _ ∈ Cm' ↔ _
    rw [hτC]
    show cl u * τ y = τ y ↔ _
    rw [hcle u hu]
    exact ⟨fun h1 => mul_right_cancel₀ (hτm y).1.ne' (by rw [h1, one_mul]), fun h1 => by rw [h1, one_mul]⟩
  have hρi : ∀ y y', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, ρ (y, u) = ρ (y', u') → u = u' ∧ (u ≠ 0 → y = y') := fun y y' u hu u' hu' he' => by
    have b1 : ∀ y : L, ∀ u ∈ Icc (0 : ℝ) 1, u * τ y < Real.pi := fun y u hu => (mul_le_of_le_one_left (hτm y).1.le hu.2).trans_lt (hτm y).2
    rcases BiSusp.mk_eq_mk.1 he' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, -⟩
    · have h3' : y = y' := h3
      subst h3'
      have h5 : cl u * τ y = cl u' * τ y := congrArg Subtype.val h4
      rw [hcle u hu, hcle u' hu'] at h5
      exact ⟨mul_right_cancel₀ (hτm y).1.ne' h5, fun _ => rfl⟩
    · have h5 : cl u * τ y = 0 := h3
      have h6 : cl u' * τ y' = 0 := h4
      rw [hcle u hu, mul_eq_zero, or_iff_left (hτm y).1.ne'] at h5
      rw [hcle u' hu', mul_eq_zero, or_iff_left (hτm y').1.ne'] at h6
      exact ⟨h5.trans h6.symm, fun h7 => absurd h5 h7⟩
    · have h5 : cl u * τ y = Real.pi := h3
      rw [hcle u hu] at h5
      exact absurd h5 (b1 y u hu).ne
  have hρs : ∀ z ∈ Hm'ᶜ, ∃ y, ∃ u ∈ Icc (0 : ℝ) 1, ρ (y, u) = z := fun z hz => by
    obtain ⟨y, t, rfl⟩ := BiSusp.mk_surjective z
    have ht : (t : ℝ) ≤ τ y := not_lt.1 fun h' => hz ((hτH y t).2 h')
    have hu : (t : ℝ) / τ y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg t.2.1 (hτm y).1.le, (div_le_one (hτm y).1).2 ht⟩
    refine ⟨y, t / τ y, hu, ?_⟩
    show BiSusp.mk y _ = _
    congr 1
    exact Subtype.ext (by show cl _ * τ y = t; rw [hcle _ hu, div_mul_cancel₀ _ (hτm y).1.ne'])
  have hkeep : ∀ z ∈ Hm'ᶜ, z ∉ Cm' → z ∈ keep Hm' := fun z hz hz' h' => by
    rw [hN.cl_Hm] at h'
    obtain ⟨-, h2⟩ := mem_iUnion.1 (h'.resolve_left hz)
    exact hz' h2
  -- the past circle is `φ_i` of `Cm i`
  have hback : ∀ i, ∀ z ∈ Cm', ∃ p : closure (T i), (p : M) ∈ Cm i ∧ (φ i p : BiSusp L) = z := fun i z hz => by
    have hz' : z ∈ closure T' := by rw [hN.cl_T ()]; exact Or.inl (Or.inr hz)
    refine ⟨(φ i).symm ⟨z, hz'⟩, ?_, by rw [Homeomorph.apply_symm_apply]⟩
    rw [← (h.data.iso i).circle, Homeomorph.apply_symm_apply]; exact hz
  have hJinj : ∀ x ∈ closure Hm, ∀ x' ∈ closure Hm, J x = J x' → x = x' := fun x hx x' hx' hxx => J.injOn (h.J_src (h.Hm_keep hx)) (h.J_src (h.Hm_keep hx')) hxx
  -- the values of the attached disc
  have hκC : ∀ i, ∀ z ∈ Cm', ∃ x ∈ Cm i, κ i z = J x := fun i z hz => by
    obtain ⟨p, hp1, rfl⟩ := hback i z hz
    exact ⟨p, hp1, k3 i p hp1⟩
  -- `K_i` off the circle never meets `J (closure Hm)`
  have hKJ : ∀ i, ∀ z ∈ keep Hm', ∀ x ∈ closure Hm, κ i z ≠ J x := fun i z hz x hx he' => by
    rw [k2 i z hz] at he'
    have := (h.capped.glue i x (h.Hm_keep hx) z hz).1 he'.symm
    rw [h.src] at this
    exact disjoint_left.1 (hM.disj_clHm_T i) hx this.1
  have hκi : ∀ i, InjOn (κ i) Hm'ᶜ := fun i z hz z' hz' he' => by
    by_cases hc : z ∈ Cm' <;> by_cases hc' : z' ∈ Cm'
    · obtain ⟨p, hp1, rfl⟩ := hback i z hc
      obtain ⟨p', hp1', rfl⟩ := hback i z' hc'
      rw [k3 i p hp1, k3 i p' hp1'] at he'
      rw [Subtype.ext (hJinj _ (hM.Cm_sub_cl i hp1) _ (hM.Cm_sub_cl i hp1') he')]
    · obtain ⟨x, hx, h1⟩ := hκC i z hc
      exact (hKJ i z' (hkeep z' hz' hc') x (hM.Cm_sub_cl i hx) (he'.symm.trans h1)).elim
    · obtain ⟨x, hx, h1⟩ := hκC i z' hc'
      exact (hKJ i z (hkeep z hz hc) x (hM.Cm_sub_cl i hx) (he'.trans h1)).elim
    · rw [k2 i z (hkeep z hz hc), k2 i z' (hkeep z' hz' hc')] at he'
      exact (K i).injOn (h.K_src i (hkeep z hz hc)) (h.K_src i (hkeep z' hz' hc')) he'
  have hCmd : ∀ i i', ∀ x, x ∈ Cm i → x ∈ Cm i' → i = i' := fun i i' x hx hx' => by
    obtain ⟨z, v, hv, rfl⟩ := hs x (hM.Cm_sub_cl i hx)
    have h1 := (hC i z v hv).1 hx
    have h2 := (hC i' z v hv).1 hx'
    rw [h1] at h2
    cases i <;> cases i' <;> simp [endv] at h2 ⊢
  have hκd : ∀ z ∈ Hm'ᶜ, ∀ z' ∈ Hm'ᶜ, κ true z ≠ κ false z' := fun z hz z' hz' he' => by
    by_cases hc : z ∈ Cm' <;> by_cases hc' : z' ∈ Cm'
    · obtain ⟨x, hx, h1⟩ := hκC true z hc
      obtain ⟨x', hx', h1'⟩ := hκC false z' hc'
      have := hJinj _ (hM.Cm_sub_cl _ hx) _ (hM.Cm_sub_cl _ hx') (h1.symm.trans (he'.trans h1'))
      cases hCmd _ _ _ hx (this ▸ hx')
    · obtain ⟨x, hx, h1⟩ := hκC true z hc
      exact hKJ false z' (hkeep z' hz' hc') x (hM.Cm_sub_cl _ hx) (he'.symm.trans h1)
    · obtain ⟨x, hx, h1⟩ := hκC false z' hc'
      exact hKJ true z (hkeep z hz hc) x (hM.Cm_sub_cl _ hx) (he'.trans h1)
    · rw [k2 _ z (hkeep z hz hc), k2 _ z' (hkeep z' hz' hc')] at he'
      cases h.capped.disj _ _ _ (hkeep z hz hc) _ (hkeep z' hz' hc') he'
  have he1 : Continuous fun q : S × ℝ => J (e (q.1, cl q.2)) := by
    refine h.contJ.comp_continuous (he.comp (continuous_fst.prodMk (hclc.comp continuous_snd))) fun q => h.Hm_keep (hm _ _ (hclm _))
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine sphere_of_three ψ (a := fun i q => κ i (ρ q)) (e := fun q => J (e (q.1, cl q.2))) (fun i => (k1 i).comp_continuous hρc hρm) he1 (fun i y y' => ?_) (fun i y y' u hu u' hu' he' => ?_)
    (fun z z' v hv v' hv' he' => ?_) (fun y y' u hu u' hu' => hκd _ (hρm _) _ (hρm _)) (fun i y z u hu v hv he' => ?_) (fun i z => ?_) (fun i y => ?_) fun x => ?_
  · show κ i (ρ (y, 0)) = κ i (ρ (y', 0))
    congr 1
    refine BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨?_, ?_⟩)) <;> (show cl 0 * _ = 0; rw [hcle 0 ⟨le_rfl, zero_le_one⟩, zero_mul])
  · exact hρi y y' u hu u' hu' (hκi i (hρm _) (hρm _) he')
  · have h1 : J (e (z, cl v)) = J (e (z', cl v')) := he'
    rw [hcle v hv, hcle v' hv'] at h1
    exact hinj z z' v hv v' hv' (hJinj _ (hm _ _ hv) _ (hm _ _ hv') h1)
  · have h1 : κ i (ρ (y, u)) = J (e (z, cl v)) := he'
    rw [hcle v hv] at h1
    by_cases hc : ρ (y, u) ∈ Cm'
    · obtain ⟨x, hx, h2⟩ := hκC i _ hc
      have h3 := hJinj _ (hM.Cm_sub_cl i hx) _ (hm z v hv) (h2.symm.trans h1)
      exact ⟨(hρC y u hu).1 hc, (hC i z v hv).1 (h3 ▸ hx)⟩
    · exact (hKJ i _ (hkeep _ (hρm _) hc) _ (hm z v hv) h1).elim
  · have hx : e (z, endv i) ∈ Cm i := (hC i z _ (endv_mem i)).2 rfl
    have hxT : e (z, endv i) ∈ closure (T i) := by rw [hM.cl_T i]; exact Or.inl (Or.inr hx)
    have hc : (φ i ⟨_, hxT⟩ : BiSusp L) ∈ Cm' := ((h.data.iso i).circle _).2 hx
    obtain ⟨y, u, hu, hy⟩ := hρs _ fun h' => hN.photon_notMem_Hm (hN.Cm_sub () hc) h'
    have hu1 : u = 1 := (hρC y u hu).1 (hy ▸ hc)
    subst hu1
    refine ⟨y, ?_⟩
    show κ i (ρ (y, 1)) = J (e (z, cl (endv i)))
    rw [hy, k3 i ⟨_, hxT⟩ hx, hcle _ (endv_mem i)]
  · have hc : ρ (y, 1) ∈ Cm' := (hρC y 1 h1m).2 rfl
    obtain ⟨x, hx, h2⟩ := hκC i _ hc
    obtain ⟨z, v, hv, rfl⟩ := hs x (hM.Cm_sub_cl i hx)
    refine ⟨z, ?_⟩
    show J (e (z, cl (endv i))) = κ i (ρ (y, 1))
    rw [h2, hcle _ (endv_mem i), (hC i z v hv).1 hx]
  · have hdisc : ∀ i, ∀ y ∈ keep Hm', K i y = x → ∃ i y, ∃ u ∈ Icc (0 : ℝ) 1, κ i (ρ (y, u)) = x := fun i y hy hyx => by
      obtain ⟨σ, u, hu, hy'⟩ := hρs y fun h' => hy (subset_closure h')
      exact ⟨i, σ, u, hu, by rw [hy', k2 i y hy, hyx]⟩
    rcases h.cases x with ⟨x', hx', h1⟩ | ⟨i, hx'⟩ | ⟨i, y, hy, h1⟩
    · obtain ⟨z, v, hv, rfl⟩ := hs x' hx'
      exact Or.inr ⟨z, v, hv, by show J (e (z, cl v)) = x; rw [hcle v hv, h1]⟩
    · rw [h.image_T] at hx'
      obtain ⟨y, hy, h1⟩ := hx'
      exact Or.inl (hdisc i y (h.T'_keep hy) h1)
    · exact Or.inl (hdisc i y (h.Hp'_keep hy) h1)

end Assemble

end PartJ

/-! ## 12. The closed past annulus of the torus, in coordinates -/

section PartK

section Torus

open PosposGlue PosposCausal PosposBoth TorusSwap

local notation "𝕄" => Causal.Minkowski 2

/-- `v ↦ v` cut to `[−1, 1]`. -/
def cut (v : ℝ) : ℝ := projIcc (-1) 1 (by norm_num) v

theorem continuous_cut : Continuous cut := continuous_subtype_val.comp continuous_projIcc

theorem cut_mem (v : ℝ) : cut v ∈ Icc (-1 : ℝ) 1 := (projIcc (-1 : ℝ) 1 (by norm_num) v).2

theorem cut_of_mem {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) : cut v = v := congrArg Subtype.val (projIcc_of_mem (by norm_num) hv)

theorem cut_sq (v : ℝ) : cut v ^ 2 ≤ 1 := by have := cut_mem v; nlinarith [this.1, this.2]

theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = (Real.cosh x)⁻¹ ^ 2 := by
  have h := Real.cosh_pos x
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith [Real.cosh_sq x]

/-- The coordinates `(−1, v/cosh(f/2), −tanh(f/2))`. -/
def hmVec (f v : ℝ) : 𝕄 := mink3 (-1) (cut v * (Real.cosh (f / 2))⁻¹) (-Real.tanh (f / 2))

theorem hmVec_sq (f v : ℝ) : (cut v * (Real.cosh (f / 2))⁻¹) ^ 2 + (-Real.tanh (f / 2)) ^ 2 = 1 - (1 - cut v ^ 2) * (Real.cosh (f / 2))⁻¹ ^ 2 := by
  rw [neg_sq, mul_pow]; linarith [one_sub_tanh_sq (f / 2)]

theorem norm_hmVec (f v : ℝ) : ‖hmVec f v‖ = 1 := by
  have h1 : ‖(hmVec f v).2‖ ^ 2 ≤ 1 := by
    rw [norm_sq_snd_two]
    show (cut v * (Real.cosh (f / 2))⁻¹) ^ 2 + (-Real.tanh (f / 2)) ^ 2 ≤ 1
    rw [hmVec_sq]
    have := mul_nonneg (sub_nonneg.2 (cut_sq v)) (sq_nonneg (Real.cosh (f / 2))⁻¹)
    linarith
  have h2 : ‖(hmVec f v).2‖ ≤ 1 := by nlinarith [norm_nonneg (hmVec f v).2]
  rw [Prod.norm_def]
  show max ‖(-1 : ℝ)‖ _ = 1
  rw [norm_neg, norm_one]; exact max_eq_left h2

/-- **The closed past half**: the point of `closure ℍ²₋` with `F = f` and transverse coordinate `v ∈ [−1, 1]`. -/
def hmPt (f v : ℝ) : HS 2 := ⟨hmVec f v, mem_sphere_zero_iff_norm.2 (norm_hmVec f v)⟩

theorem coe_hmPt (f v : ℝ) : (hmPt f v : 𝕄) = hmVec f v := rfl

theorem continuous_hmPt : Continuous fun w : ℝ × ℝ => hmPt w.1 w.2 := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun w : ℝ × ℝ => cut w.2 * (Real.cosh (w.1 / 2))⁻¹ :=
    (continuous_cut.comp continuous_snd).mul ((Real.continuous_cosh.comp (by fun_prop)).inv₀ fun w => (Real.cosh_pos _).ne')
  have h2 : Continuous fun w : ℝ × ℝ => Real.tanh (w.1 / 2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (by fun_prop)).div (Real.continuous_cosh.comp (by fun_prop)) fun w => (Real.cosh_pos _).ne'
  unfold hmVec mink3
  fun_prop

theorem minkQ_hmPt (f v : ℝ) : Causal.Flat.minkQ (hmPt f v : 𝕄) = -((1 - cut v ^ 2) * (Real.cosh (f / 2))⁻¹ ^ 2) := by
  rw [minkQ_coords]
  show -(-1 : ℝ) ^ 2 + (cut v * (Real.cosh (f / 2))⁻¹) ^ 2 + (-Real.tanh (f / 2)) ^ 2 = _
  linarith [hmVec_sq f v]

theorem hsTorusP_hmPt (f v : ℝ) : hsTorusP (hmPt f v) = 1 + Real.tanh (f / 2) ∧ hsTorusM (hmPt f v) = 1 - Real.tanh (f / 2) := by
  have hq : Causal.Flat.minkQ (hmPt f v : 𝕄) ≤ 0 := by
    rw [minkQ_hmPt]; exact neg_nonpos.2 (mul_nonneg (sub_nonneg.2 (cut_sq v)) (sq_nonneg _))
  have h1 := Real.tanh_lt_one (f / 2)
  have h2 := Real.neg_one_lt_tanh (f / 2)
  constructor
  · rw [hsTorusP, if_pos hq]
    show |(-1 : ℝ) + -Real.tanh (f / 2)| = _
    rw [← neg_add, abs_neg, abs_of_pos (by linarith)]
  · rw [hsTorusM, if_pos hq]
    show |(-1 : ℝ) - -Real.tanh (f / 2)| = _
    rw [abs_of_neg (by linarith)]; ring

theorem hmPt_mem (f v : ℝ) : hmPt f v ∈ hsTorusOmega := by
  obtain ⟨h1, h2⟩ := hsTorusP_hmPt f v
  rw [mem_hsTorusOmega, h1, h2]
  exact ⟨by linarith [Real.neg_one_lt_tanh (f / 2)], by linarith [Real.tanh_lt_one (f / 2)]⟩

theorem hsTorusF_hmPt (f v : ℝ) : hsTorusF (hmPt f v) = f := by
  obtain ⟨h1, h2⟩ := hsTorusP_hmPt f v
  have h3 := Real.neg_one_lt_tanh (f / 2)
  have h4 := Real.tanh_lt_one (f / 2)
  rw [hsTorusF, h1, h2, ← Real.log_div (by linarith) (by linarith), hsTorus_tanh_ratio, show 2 * (f / 2) = f by ring, Real.log_exp]

/-- A point of `HS²` is determined by its ray. -/
theorem eq_of_coe_smul {σ τ : HS 2} {c : ℝ} (hc : 0 < c) (h : (σ : 𝕄) = c • (τ : 𝕄)) : σ = τ := by
  have h1 : ‖(σ : 𝕄)‖ = 1 := mem_sphere_zero_iff_norm.1 σ.2
  have h2 : ‖(τ : 𝕄)‖ = 1 := mem_sphere_zero_iff_norm.1 τ.2
  rw [h, norm_smul, h2, mul_one, Real.norm_of_nonneg hc.le] at h1
  subst h1
  exact Subtype.ext (by rw [h, one_smul])

theorem smul_mink3 (c t x y : ℝ) : c • mink3 t x y = mink3 (c * t) (c * x) (c * y) := mink3_ext rfl (by simp) (by simp)

/-- **The boost translates `F`** and keeps the transverse coordinate. -/
theorem boost_hmPt (a f v : ℝ) : HS.boost (1 : Fin 2) a • hmPt f v = hmPt (f + 2 * a) v := by
  obtain ⟨c, hc, h⟩ := HS.exists_coe_smul (HS.boost (1 : Fin 2) a) (hmPt f v)
  have k1 := Real.cosh_pos (f / 2)
  have k2 := Real.cosh_pos ((f + 2 * a) / 2)
  have e : (HS.boost (1 : Fin 2) a : 𝕄 ≃ₗ[ℝ] 𝕄) (hmPt f v : 𝕄) = (Real.cosh ((f + 2 * a) / 2) / Real.cosh (f / 2)) • (hmPt (f + 2 * a) v : 𝕄) := by
    rw [coe_hmPt, coe_hmPt, hmVec, hmVec, boost_one_mink3, smul_mink3]
    have c1 : Real.cosh ((f + 2 * a) / 2) = Real.cosh (f / 2) * Real.cosh a + Real.sinh (f / 2) * Real.sinh a := by
      rw [show (f + 2 * a) / 2 = f / 2 + a by ring, Real.cosh_add]
    have s1 : Real.sinh ((f + 2 * a) / 2) = Real.sinh (f / 2) * Real.cosh a + Real.cosh (f / 2) * Real.sinh a := by
      rw [show (f + 2 * a) / 2 = f / 2 + a by ring, Real.sinh_add]
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    congr 1
    · field_simp; rw [c1]; ring
    · field_simp
    · field_simp; rw [s1]; ring
  rw [e, smul_smul] at h
  exact eq_of_coe_smul (mul_pos hc (div_pos k2 k1)) h

theorem rotPi_hmPt (f v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 1) : rotPi • hmPt f v = hmPt (-f) (-v) := by
  apply Subtype.ext
  rw [coe_rotPi_smul, coe_hmPt, coe_hmPt, hmVec, hmVec, rotPi_mink3, cut_of_mem hv, cut_of_mem ⟨by linarith [hv.2], by linarith [hv.1]⟩, neg_div, Real.cosh_neg, Real.tanh_neg]
  ring_nf

/-- **Every point of `ℍ²₋` is one of them.** -/
theorem exists_hmPt {σ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece false)) : ∃ f, ∃ v ∈ Ioo (-1 : ℝ) 1, hmPt f v = σ := by
  obtain ⟨h1, h2⟩ := coords_of_mem_hypPiece hσ
  set x := (σ : 𝕄).2 0
  set y := (σ : 𝕄).2 1
  have hy : -y ∈ Ioo (-1 : ℝ) 1 := by constructor <;> nlinarith [sq_nonneg x]
  set f := 2 * Real.artanh (-y) with hf
  have ht : Real.tanh (f / 2) = -y := by rw [hf, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tanh_artanh hy]
  have hk := Real.cosh_pos (f / 2)
  have hsq := one_sub_tanh_sq (f / 2)
  rw [ht, neg_sq] at hsq
  have hv2 : (x * Real.cosh (f / 2)) ^ 2 < 1 := by
    have h3 : x ^ 2 < (Real.cosh (f / 2))⁻¹ ^ 2 := by linarith
    have h4 := mul_lt_mul_of_pos_right h3 (pow_pos hk 2)
    rwa [← mul_pow, ← mul_pow, inv_mul_cancel₀ hk.ne', one_pow] at h4
  have hv : x * Real.cosh (f / 2) ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (by rw [← sq_abs] at hv2; nlinarith [abs_nonneg (x * Real.cosh (f / 2))])
  refine ⟨f, _, hv, Subtype.ext ?_⟩
  rw [coe_hmPt, hmVec, cut_of_mem ⟨hv.1.le, hv.2.le⟩, ht, neg_neg, mul_assoc, mul_inv_cancel₀ hk.ne', mul_one, eq_mink3 (σ : 𝕄), h1]
  rfl

theorem hmPt_mem_hyp {f v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) : hmPt f v ∈ HS.piece 2 (hypPiece false) := by
  have hc := cut_of_mem ⟨hv.1.le, hv.2.le⟩
  refine mem_hypPiece_of_coords rfl ?_
  show (cut v * (Real.cosh (f / 2))⁻¹) ^ 2 + (-Real.tanh (f / 2)) ^ 2 < 1
  rw [hmVec_sq, hc]
  have : 0 < (1 - v ^ 2) * (Real.cosh (f / 2))⁻¹ ^ 2 := mul_pos (by nlinarith [hv.1, hv.2]) (pow_pos (inv_pos.2 (Real.cosh_pos _)) 2)
  linarith

variable {ζ : ℝ}

/-- The class in the torus. -/
def mT (ζ : ℝ) (f v : ℝ) : Tor ζ := orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (hmPt f v) (hmPt_mem f v))

theorem continuous_mT : Continuous fun w : ℝ × ℝ => mT ζ w.1 w.2 :=
  continuous_quot_mk.comp (Continuous.subtype_mk continuous_hmPt _)

theorem mT_add (f v : ℝ) (n : ℤ) : mT ζ (f + n * (2 * ζ)) v = mT ζ f v := by
  rw [mT, mT, ← orbitMk_smul (Multiplicative.ofAdd n) (HSTorus.mk ζ (hmPt f v) _)]
  refine congrArg _ (HSTorus.ext ?_)
  rw [HSTorus.val_smul, toAdd_ofAdd]
  show _ = HS.boost (1 : Fin 2) ((n : ℝ) * ζ) • hmPt f v
  rw [boost_hmPt]
  show hmPt _ _ = _
  congr 1; ring

theorem mT_eq {f f' v v' : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (hv' : v' ∈ Icc (-1 : ℝ) 1) (h : mT ζ f v = mT ζ f' v') : (∃ n : ℤ, f' = f + n * (2 * ζ)) ∧ v = v' := by
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq h
  have h1 := congrArg HSTorus.val hn
  rw [HSTorus.val_smul] at h1
  have h2 : HS.boost (1 : Fin 2) ((n.toAdd : ℝ) * ζ) • hmPt f v = hmPt f' v' := h1
  rw [boost_hmPt] at h2
  have h3 := congrArg hsTorusF h2
  rw [hsTorusF_hmPt, hsTorusF_hmPt] at h3
  refine ⟨⟨n.toAdd, by rw [← h3]; ring⟩, ?_⟩
  rw [h3] at h2
  have h4 : cut v * (Real.cosh (f' / 2))⁻¹ = cut v' * (Real.cosh (f' / 2))⁻¹ := congrArg (fun σ : HS 2 => (σ : 𝕄).2 0) h2
  rw [cut_of_mem hv, cut_of_mem hv'] at h4
  exact mul_right_cancel₀ (inv_ne_zero (Real.cosh_pos _).ne') h4

theorem swap_mT (f : ℝ) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) : swap (mT ζ f v) = mT ζ (-f) (-v) := by
  rw [mT, swap_orbitMk]
  exact congrArg _ (HSTorus.ext (rotPi_hmPt f v hv))

/-- The photon `x = −u₀` is the point `f = 0`, `v = −1`. -/
theorem hmPt_zero : hmPt 0 (-1) = -(baseU : HS 2) := by
  apply Subtype.ext
  have hb : ((baseU : HS 2) : 𝕄) = mink3 1 1 0 := by
    rw [baseU, coe_rp1ToBdPlus]; simp
  rw [coe_hmPt, hmVec, cut_of_mem ⟨le_rfl, by norm_num⟩, coe_neg_sphere, hb]
  refine mink3_ext ?_ ?_ ?_ <;> simp

theorem mT_mem_K (n : ℤ) : mT ζ (n * (2 * ζ)) (-1) ∈ K ζ baseU := by
  have h : mT ζ (n * (2 * ζ)) (-1) = mT ζ 0 (-1) := by have := mT_add (ζ := ζ) 0 (-1) n; rwa [zero_add] at this
  rw [h]
  refine ⟨HSTorus.mk ζ (hmPt 0 (-1)) (hmPt_mem _ _), ?_, rfl⟩
  show hmPt 0 (-1) ∈ closure (leafOver 1 (one_pow 2) baseU)
  rw [hmPt_zero, closure_leafOver]; exact Or.inr (Or.inr rfl)

theorem of_mT_mem_K {f v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (h : mT ζ f v ∈ K ζ baseU) : v = -1 ∧ ∃ n : ℤ, f = n * (2 * ζ) := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq he.symm
  have h1 := congrArg HSTorus.val hn
  rw [HSTorus.val_smul] at h1
  have h2 : HS.boost (1 : Fin 2) ((n.toAdd : ℝ) * ζ) • hmPt f v = x.val := h1
  rw [boost_hmPt] at h2
  have hF := hsTorusF_of_mem_closure_leaf hx
  rw [← h2, hsTorusF_hmPt, hsTorusF_baseU] at hF
  have hf : f = (-n.toAdd : ℤ) * (2 * ζ) := by push_cast; linarith
  refine ⟨?_, _, hf⟩
  -- the point is a photon
  obtain ⟨hcl, -⟩ := (mem_closure_leafOver_iff baseU).1 hx
  rw [← h2, hF] at hcl
  have hq : 0 ≤ Causal.Flat.minkQ (hmPt 0 v : 𝕄) := hcl
  rw [minkQ_hmPt, cut_of_mem hv, neg_nonneg] at hq
  have hk : 0 < (Real.cosh ((0 : ℝ) / 2))⁻¹ ^ 2 := pow_pos (inv_pos.2 (Real.cosh_pos _)) 2
  have hq' : 1 - v ^ 2 ≤ 0 := by by_contra h'; exact absurd hq (not_le.2 (mul_pos (not_le.1 h') hk))
  have h1v : v = 1 ∨ v = -1 := by
    rcases mul_eq_zero.1 (show (v - 1) * (v + 1) = 0 by nlinarith [hv.1, hv.2]) with h' | h'
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  refine h1v.resolve_left fun hv1 => ?_
  subst hv1
  -- `v = 1` is on the other leaf
  have h3 : mT ζ f 1 ∈ Kτ ζ := by
    rw [← swap_image_K_baseU]
    refine ⟨mT ζ ((n.toAdd : ℤ) * (2 * ζ)) (-1), mT_mem_K _, ?_⟩
    rw [swap_mT _ ⟨le_rfl, by norm_num⟩, neg_neg, hf]; congr 1; push_cast; ring
  exact disjoint_left.1 disjoint_K_Kτ ⟨x, hx, he⟩ h3

theorem of_mT_mem_Kτ {f v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (h : mT ζ f v ∈ Kτ ζ) : v = 1 ∧ ∃ n : ℤ, f = n * (2 * ζ) := by
  rw [← swap_image_K_baseU] at h
  obtain ⟨m, hm, he⟩ := h
  have h1 : mT ζ (-f) (-v) ∈ K ζ baseU := by rw [← swap_mT f hv, ← he, swap_swap]; exact hm
  obtain ⟨h2, n, h3⟩ := of_mT_mem_K ⟨by linarith [hv.2], by linarith [hv.1]⟩ h1
  exact ⟨by linarith, -n, by push_cast; linarith⟩

theorem mT_mem_Kτ (n : ℤ) : mT ζ (n * (2 * ζ)) 1 ∈ Kτ ζ := by
  rw [← swap_image_K_baseU]
  refine ⟨mT ζ ((-n : ℤ) * (2 * ζ)) (-1), mT_mem_K _, ?_⟩
  rw [swap_mT _ ⟨le_rfl, by norm_num⟩, neg_neg]; congr 1; push_cast; ring

end Torus

end PartK

/-! ## 13. The closure of the past annulus of `S̄₂` -/

section PartQ

section Closure

open PosposGlue PosposCausal PosposBoth TorusSwap PosposBothComplete PosposComplete PosposBothAssembly

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU} {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ}
  {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}

/-- The torus minus the two closed leaves, in `S̄₂`. -/
def torMap (D : CutChart C baseU) (hζ : 0 < ζ) (m : M₀ hζ) : SbarSpace D hζ := b₁ D hζ (kY D hζ m)

theorem isOpenEmbedding_torMap : IsOpenEmbedding (torMap D hζ) :=
  (isIsoEmbedding_b₁ D hζ).isOpenEmbedding.comp (isIsoEmbedding_kY D hζ).isOpenEmbedding

theorem torMap_notMem_sing (h : Assembled D hζ l Ψ) (m : M₀ hζ) : torMap D hζ m ∉ (Sbar D hζ).sing := by
  have h1 : torMap D hζ m ∈ (Sbar D hζ).singᶜ := by
    rw [← h.isFullIso.target_eq, torMap, ← h.isFullIso.map_k m]
    exact Ψ.map_source (h.isFullIso.toIsRegIso.mem_source _)
  exact h1

/-- **`mT` in `M₀`** off the points `(2nζ, ±1)`. -/
theorem mT_cut (f v : ℝ) : mT ζ f v = mT ζ f (cut v) := by
  have : hmPt f v = hmPt f (cut v) := Subtype.ext (by rw [coe_hmPt, coe_hmPt, hmVec, hmVec, cut_of_mem (cut_mem v)])
  exact congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext (σ := HSTorus.mk ζ _ (hmPt_mem f v)) (τ := HSTorus.mk ζ _ (hmPt_mem f (cut v))) this)

theorem mT_mem_M₀_of_Ioo {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) (f : ℝ) : mT ζ f v ∈ M₀ hζ := by
  have hv' : v ∈ Icc (-1 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  rintro (h | h)
  · exact hv.1.ne' (of_mT_mem_K hv' h).1
  · exact hv.2.ne (of_mT_mem_Kτ hv' h).1

theorem torMap_mem_hypPart (h : Assembled D hζ l Ψ) {f v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) : torMap D hζ ⟨mT ζ f v, mT_mem_M₀_of_Ioo hv f⟩ ∈ (Sbar D hζ).hypPart false := by
  rw [(h.hypRegions_eq false).2.1, PosposBothRegions.hypPart_eq]
  refine ⟨_, ⟨⟨mT ζ f v, mT_mem_M₀_of_Ioo hv f⟩, ?_, rfl⟩, h.isFullIso.map_k _⟩
  show mT ζ f v ∈ (hsTorusQuotient hζ).hypPart false
  rw [hsTorusQuotient_hypPart]
  exact ⟨_, hmPt_mem_hyp hv, rfl⟩

theorem exists_torMap_of_hypPart (h : Assembled D hζ l Ψ) {z : SbarSpace D hζ} (hz : z ∈ (Sbar D hζ).hypPart false) :
    ∃ f, ∃ v, ∃ hv : v ∈ Ioo (-1 : ℝ) 1, torMap D hζ ⟨mT ζ f v, mT_mem_M₀_of_Ioo hv f⟩ = z := by
  rw [(h.hypRegions_eq false).2.1, PosposBothRegions.hypPart_eq] at hz
  obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := hz
  have hm' : (m : Tor ζ) ∈ (hsTorusQuotient hζ).hypPart false := hm
  rw [hsTorusQuotient_hypPart] at hm'
  obtain ⟨x, hx, hxm⟩ := hm'
  obtain ⟨f, v, hv, he⟩ := exists_hmPt hx
  refine ⟨f, v, hv, ?_⟩
  have : (⟨mT ζ f v, mT_mem_M₀_of_Ioo hv f⟩ : M₀ hζ) = m := Subtype.ext (by
    rw [← hxm]; exact congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext (σ := HSTorus.mk ζ _ (hmPt_mem f v)) (τ := x) he))
  rw [this]; exact (h.isFullIso.map_k m).symm

theorem photonPt_eq_hmPt (s : ℝ) : PosposBothRegions.photonPt s false = hmPt s (-1) := by
  apply Subtype.ext
  rw [PosposBothRegions.coe_photonPt_false, coe_hmPt, hmVec, cut_of_mem ⟨le_rfl, by norm_num⟩]
  refine mink3_ext ?_ ?_ ?_ <;> simp

theorem arcM_eq (s : Ioo 0 (2 * ζ)) : ((arcM hζ false s : M₀ hζ) : Tor ζ) = mT ζ s (-1) :=
  congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext (photonPt_eq_hmPt s))

/-- **The past circle beside `T₁`**: `x̄₁` and the points `(s, −1)`. -/
theorem mem_circ_true (h : Assembled D hζ l Ψ) {z : SbarSpace D hζ} :
    z ∈ circOf Ψ true false ↔ z = x₁ D hζ ∨ ∃ s : Ioo 0 (2 * ζ), ∃ hm : mT ζ s (-1) ∈ M₀ hζ, torMap D hζ ⟨mT ζ s (-1), hm⟩ = z := by
  show z ∈ insert (apex₁ D hζ false) (range (arcS D hζ Ψ false)) ↔ _
  rw [mem_insert_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s, arcM_eq (hζ := hζ) s ▸ (arcM hζ false s).2, ?_⟩
    rw [arcS, h.isFullIso.map_k]
    exact congrArg (torMap D hζ) (Subtype.ext (arcM_eq s).symm)
  · rintro ⟨s, hm, rfl⟩
    refine ⟨s, ?_⟩
    rw [arcS, h.isFullIso.map_k]
    exact congrArg (torMap D hζ) (Subtype.ext (arcM_eq s))

theorem Tbar_torMap (m : M₀ hζ) : Tbar D hζ (torMap D hζ m) = torMap D hζ (σ hζ m) := TauDouble.T_ι₁_k _ _

/-- **The past circle beside `T₂`**: `x̄₂` and the points `(−s, 1)`. -/
theorem mem_circ_false (h : Assembled D hζ l Ψ) {z : SbarSpace D hζ} :
    z ∈ circOf Ψ false false ↔ z = x₂ D hζ ∨ ∃ s : Ioo 0 (2 * ζ), ∃ hm : mT ζ (-s) 1 ∈ M₀ hζ, torMap D hζ ⟨mT ζ (-s) 1, hm⟩ = z := by
  have hsw : ∀ s : ℝ, swap (mT ζ s (-1)) = mT ζ (-s) 1 := fun s => by rw [swap_mT _ ⟨le_rfl, by norm_num⟩, neg_neg]
  have h1 : Tbar D hζ (x₁ D hζ) = x₂ D hζ := (Tbar_apices D hζ).1
  show z ∈ Tbar D hζ '' circOf Ψ true false ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (mem_circ_true h).1 hw with rfl | ⟨s, hm, rfl⟩
    · exact Or.inl h1
    · refine Or.inr ⟨s, by rw [← hsw]; exact (swap_mem_M₀_iff hζ).2 hm, ?_⟩
      rw [Tbar_torMap]
      exact congrArg (torMap D hζ) (Subtype.ext (hsw s).symm)
  · rintro (rfl | ⟨s, hm, rfl⟩)
    · exact ⟨_, (mem_circ_true h).2 (Or.inl rfl), h1⟩
    · have hm' : mT ζ s (-1) ∈ M₀ hζ := by rw [← swap_mem_M₀_iff, hsw]; exact hm
      refine ⟨_, (mem_circ_true h).2 (Or.inr ⟨s, hm', rfl⟩), ?_⟩
      rw [Tbar_torMap]
      exact congrArg (torMap D hζ) (Subtype.ext (hsw s))

open Classical in
/-- **The closed past annulus**: `(f, v) ↦` the point of the torus of coordinates `(f, v)`; the two missing points are `x̄₁` and `x̄₂`. -/
def annMap (D : CutChart C baseU) (hζ : 0 < ζ) (w : ℝ × ℝ) : SbarSpace D hζ :=
  if hm : mT ζ w.1 w.2 ∈ M₀ hζ then torMap D hζ ⟨_, hm⟩ else if mT ζ w.1 w.2 ∈ K ζ baseU then x₁ D hζ else x₂ D hζ

theorem annMap_of_mem {w : ℝ × ℝ} (hm : mT ζ w.1 w.2 ∈ M₀ hζ) : annMap D hζ w = torMap D hζ ⟨_, hm⟩ := dif_pos hm

theorem annMap_of_K {w : ℝ × ℝ} (hm : mT ζ w.1 w.2 ∈ K ζ baseU) : annMap D hζ w = x₁ D hζ := by
  rw [annMap, dif_neg fun h => h (Or.inl hm), if_pos hm]

theorem annMap_of_Kτ {w : ℝ × ℝ} (hm : mT ζ w.1 w.2 ∈ Kτ ζ) : annMap D hζ w = x₂ D hζ := by
  rw [annMap, dif_neg fun h => h (Or.inr hm), if_neg fun h => disjoint_left.1 disjoint_K_Kτ h hm]

theorem mT_cases (hζ : 0 < ζ) (w : ℝ × ℝ) : mT ζ w.1 w.2 ∈ M₀ hζ ∨ mT ζ w.1 w.2 ∈ K ζ baseU ∨ mT ζ w.1 w.2 ∈ Kτ ζ := by
  by_cases h : mT ζ w.1 w.2 ∈ M₀ hζ
  · exact Or.inl h
  · exact Or.inr (by by_contra h'; exact h fun h'' => h' h'')

theorem x₁_mem_sing : x₁ D hζ ∈ (Sbar D hζ).sing := by rw [Sbar_sing]; exact Or.inl rfl

theorem x₂_mem_sing : x₂ D hζ ∈ (Sbar D hζ).sing := by rw [Sbar_sing]; exact Or.inr (Or.inr (Or.inl rfl))

theorem exists_shift (hζ : 0 < ζ) (f : ℝ) : (∃ n : ℤ, f = n * (2 * ζ)) ∨ ∃ s ∈ Ioo 0 (2 * ζ), ∃ n : ℤ, f = s + n * (2 * ζ) := by
  have h2 : 0 < 2 * ζ := by linarith
  have h1 := Int.floor_le (f / (2 * ζ))
  have h3 := Int.lt_floor_add_one (f / (2 * ζ))
  set n := ⌊f / (2 * ζ)⌋
  rw [le_div_iff₀ h2] at h1
  rw [div_lt_iff₀ h2] at h3
  rcases h1.eq_or_lt with h | h
  · exact Or.inl ⟨n, h.symm⟩
  · exact Or.inr ⟨f - n * (2 * ζ), ⟨by linarith, by linarith⟩, n, by ring⟩

/-- `annMap (f, v)` is on the circle beside `T₁` for `v = −1`. -/
theorem annMap_mem_circ_true (h : Assembled D hζ l Ψ) (f : ℝ) : annMap D hζ (f, -1) ∈ circOf Ψ true false := by
  rw [mem_circ_true h]
  rcases exists_shift hζ f with ⟨n, rfl⟩ | ⟨s, hs, n, rfl⟩
  · exact Or.inl (annMap_of_K (mT_mem_K n))
  · have he : mT ζ (s + n * (2 * ζ)) (-1) = mT ζ s (-1) := mT_add _ _ _
    have hm : mT ζ s (-1) ∈ M₀ hζ := arcM_eq (hζ := hζ) ⟨s, hs⟩ ▸ (arcM hζ false ⟨s, hs⟩).2
    refine Or.inr ⟨⟨s, hs⟩, hm, ?_⟩
    rw [annMap_of_mem (w := (s + n * (2 * ζ), -1)) (by show mT ζ _ _ ∈ _; rw [he]; exact hm)]
    exact congrArg (torMap D hζ) (Subtype.ext he.symm)

theorem annMap_mem_circ_false (h : Assembled D hζ l Ψ) (f : ℝ) : annMap D hζ (f, 1) ∈ circOf Ψ false false := by
  rw [mem_circ_false h]
  rcases exists_shift hζ (-f) with ⟨n, hn⟩ | ⟨s, hs, n, hn⟩
  · have hf : f = (-n : ℤ) * (2 * ζ) := by push_cast; linarith
    subst hf
    exact Or.inl (annMap_of_Kτ (mT_mem_Kτ (-n)))
  · have hf : f = -s + (-n : ℤ) * (2 * ζ) := by push_cast; linarith
    subst hf
    have he : mT ζ (-s + (-n : ℤ) * (2 * ζ)) 1 = mT ζ (-s) 1 := mT_add _ _ _
    have hm : mT ζ (-s) 1 ∈ M₀ hζ := by
      have h1 : mT ζ s (-1) ∈ M₀ hζ := arcM_eq (hζ := hζ) ⟨s, hs⟩ ▸ (arcM hζ false ⟨s, hs⟩).2
      have h2 := (swap_mem_M₀_iff hζ).2 h1
      rwa [swap_mT _ ⟨le_rfl, by norm_num⟩, neg_neg] at h2
    refine Or.inr ⟨⟨s, hs⟩, hm, ?_⟩
    rw [annMap_of_mem (w := (-s + (-n : ℤ) * (2 * ζ), 1)) (by show mT ζ _ _ ∈ _; rw [he]; exact hm)]
    exact congrArg (torMap D hζ) (Subtype.ext he.symm)

theorem annMap_cut (w : ℝ × ℝ) : annMap D hζ w = annMap D hζ (w.1, cut w.2) := by
  have := mT_cut (ζ := ζ) w.1 w.2
  rcases mT_cases hζ w with hm | hm | hm
  · rw [annMap_of_mem hm, annMap_of_mem (w := (w.1, cut w.2)) (by show mT ζ _ _ ∈ _; rw [← this]; exact hm)]
    exact congrArg (torMap D hζ) (Subtype.ext this)
  · rw [annMap_of_K hm, annMap_of_K (w := (w.1, cut w.2)) (by show mT ζ _ _ ∈ _; rw [← this]; exact hm)]
  · rw [annMap_of_Kτ hm, annMap_of_Kτ (w := (w.1, cut w.2)) (by show mT ζ _ _ ∈ _; rw [← this]; exact hm)]

theorem annMap_mem_closure (h : Assembled D hζ l Ψ) (hl : l < -Real.tanh (ζ / 4)) (w : ℝ × ℝ) : annMap D hζ w ∈ closure ((Sbar D hζ).hypPart false) := by
  have hR := ring_double h hl
  rw [annMap_cut]
  obtain ⟨h1, h2⟩ := cut_mem w.2
  rcases h1.eq_or_lt with e | h1
  · rw [← e]; exact hR.Cm_sub_cl true (annMap_mem_circ_true h _)
  · rcases h2.eq_or_lt with e | h2
    · rw [e]; exact hR.Cm_sub_cl false (annMap_mem_circ_false h _)
    · rw [annMap_of_mem (w := (w.1, cut w.2)) (mT_mem_M₀_of_Ioo ⟨h1, h2⟩ _)]
      exact subset_closure (torMap_mem_hypPart h ⟨h1, h2⟩)

/-- **`annMap` is onto `closure ℍ²₋(S̄₂)`.** -/
theorem annMap_surj (h : Assembled D hζ l Ψ) (hl : l < -Real.tanh (ζ / 4)) {z : SbarSpace D hζ} (hz : z ∈ closure ((Sbar D hζ).hypPart false)) :
    ∃ f, ∃ v ∈ Icc (-1 : ℝ) 1, annMap D hζ (f, v) = z := by
  have hR := ring_double h hl
  rw [hR.cl_Hm] at hz
  have h0 : ∀ v, mT ζ 0 v = mT ζ ((0 : ℤ) * (2 * ζ)) v := fun v => by rw [Int.cast_zero, zero_mul]
  rcases hz with hz | hz
  · obtain ⟨f, v, hv, rfl⟩ := exists_torMap_of_hypPart h hz
    exact ⟨f, v, ⟨hv.1.le, hv.2.le⟩, annMap_of_mem _⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    cases i
    · rcases (mem_circ_false h).1 hi with rfl | ⟨s, hm, rfl⟩
      · exact ⟨0, 1, ⟨by norm_num, le_rfl⟩, annMap_of_Kτ (by show mT ζ 0 1 ∈ _; rw [h0]; exact mT_mem_Kτ 0)⟩
      · exact ⟨-s, 1, ⟨by norm_num, le_rfl⟩, annMap_of_mem _⟩
    · rcases (mem_circ_true h).1 hi with rfl | ⟨s, hm, rfl⟩
      · exact ⟨0, -1, ⟨le_rfl, by norm_num⟩, annMap_of_K (by show mT ζ 0 (-1) ∈ _; rw [h0]; exact mT_mem_K 0)⟩
      · exact ⟨s, -1, ⟨le_rfl, by norm_num⟩, annMap_of_mem _⟩

/-- **The fibres of `annMap`.** -/
theorem annMap_eq_iff (h : Assembled D hζ l Ψ) {f f' v v' : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) (hv' : v' ∈ Icc (-1 : ℝ) 1) :
    annMap D hζ (f, v) = annMap D hζ (f', v') ↔ (∃ n : ℤ, f' = f + n * (2 * ζ)) ∧ v = v' := by
  constructor
  · intro he
    have hns := torMap_notMem_sing h
    have hx : x₁ D hζ ≠ x₂ D hζ := (apices_distinct D hζ).2.1
    rcases mT_cases hζ (f, v) with hm | hm | hm <;> rcases mT_cases hζ (f', v') with hm' | hm' | hm'
    · rw [annMap_of_mem hm, annMap_of_mem hm'] at he
      exact mT_eq hv hv' (congrArg Subtype.val (isOpenEmbedding_torMap.injective he))
    · rw [annMap_of_mem hm, annMap_of_K hm'] at he
      exact (hns _ (he ▸ x₁_mem_sing)).elim
    · rw [annMap_of_mem hm, annMap_of_Kτ hm'] at he
      exact (hns _ (he ▸ x₂_mem_sing)).elim
    · rw [annMap_of_K hm, annMap_of_mem hm'] at he
      exact (hns _ (he ▸ x₁_mem_sing)).elim
    · obtain ⟨h1, n, h2⟩ := of_mT_mem_K hv hm
      obtain ⟨h1', n', h2'⟩ := of_mT_mem_K hv' hm'
      have e1 : f = n * (2 * ζ) := h2
      have e2 : f' = n' * (2 * ζ) := h2'
      exact ⟨⟨n' - n, by rw [e1, e2]; push_cast; ring⟩, h1.trans h1'.symm⟩
    · rw [annMap_of_K hm, annMap_of_Kτ hm'] at he; exact (hx he).elim
    · rw [annMap_of_Kτ hm, annMap_of_mem hm'] at he
      exact (hns _ (he ▸ x₂_mem_sing)).elim
    · rw [annMap_of_Kτ hm, annMap_of_K hm'] at he; exact (hx he.symm).elim
    · obtain ⟨h1, n, h2⟩ := of_mT_mem_Kτ hv hm
      obtain ⟨h1', n', h2'⟩ := of_mT_mem_Kτ hv' hm'
      have e1 : f = n * (2 * ζ) := h2
      have e2 : f' = n' * (2 * ζ) := h2'
      exact ⟨⟨n' - n, by rw [e1, e2]; push_cast; ring⟩, h1.trans h1'.symm⟩
  · rintro ⟨⟨n, rfl⟩, rfl⟩
    have he := mT_add (ζ := ζ) f v n
    rcases mT_cases hζ (f, v) with hm | hm | hm
    · rw [annMap_of_mem hm, annMap_of_mem (w := (f + n * (2 * ζ), v)) (by show mT ζ _ _ ∈ _; rw [he]; exact hm)]
      exact congrArg (torMap D hζ) (Subtype.ext he.symm)
    · rw [annMap_of_K hm, annMap_of_K (w := (f + n * (2 * ζ), v)) (by show mT ζ _ _ ∈ _; rw [he]; exact hm)]
    · rw [annMap_of_Kτ hm, annMap_of_Kτ (w := (f + n * (2 * ζ), v)) (by show mT ζ _ _ ∈ _; rw [he]; exact hm)]

/-- **`annMap` is continuous**, at the two missing points too: a cluster value there is not a point of the torus, whose points are open in `S̄₂`, and the open sets `U ⊇ K`, `τU ⊇ τK` separate `x̄₁` from `x̄₂`. -/
theorem continuous_annMap (h : Assembled D hζ l Ψ) (hl : l < -Real.tanh (ζ / 4)) : Continuous (annMap D hζ) := by
  haveI := t2Space_hsTorusOrbits hζ
  haveI := compactSpace_hsTorusOrbits hζ
  haveI := D.t2Space hζ hsTorusX_baseU
  haveI := h.compactSpace
  haveI := h.t2Space
  have hR := ring_double h hl
  have hmc := continuous_mT (ζ := ζ)
  have hns := torMap_notMem_sing h
  -- a cluster value at a missing point is a singular point
  have hsing : ∀ w₀ : ℝ × ℝ, mT ζ w₀.1 w₀.2 ∉ M₀ hζ → ∀ q, MapClusterPt q (𝓝 w₀) (annMap D hζ) → q = x₁ D hζ ∨ q = x₂ D hζ := by
    intro w₀ hw₀ q hq
    have hqcl : q ∈ closure ((Sbar D hζ).hypPart false) := by
      by_contra hc
      obtain ⟨w, hw⟩ := (hq.frequently (isClosed_closure.isOpen_compl.mem_nhds hc)).exists
      exact hw (annMap_mem_closure h hl w)
    obtain ⟨f, v, hv, rfl⟩ := annMap_surj h hl hqcl
    rcases mT_cases hζ (f, v) with hm | hm | hm
    · exfalso
      have hne : mT ζ f v ≠ mT ζ w₀.1 w₀.2 := fun he => hw₀ (he ▸ hm)
      obtain ⟨O, O', hO, hO', hxO, hxO', hd⟩ := t2_separation hne
      rw [annMap_of_mem hm] at hq
      have hU : torMap D hζ '' (Subtype.val ⁻¹' O) ∈ 𝓝 (torMap D hζ ⟨_, hm⟩) :=
        (isOpenEmbedding_torMap.isOpenMap _ (hO.preimage continuous_subtype_val)).mem_nhds ⟨_, hxO, rfl⟩
      obtain ⟨w, hw, hwO⟩ := ((hq.frequently hU).and_eventually (hmc.continuousAt.eventually_mem (hO'.mem_nhds hxO'))).exists
      obtain ⟨m, hmO, hmw⟩ := hw
      rcases mT_cases hζ w with hm' | hm' | hm'
      · rw [annMap_of_mem hm'] at hmw
        have := isOpenEmbedding_torMap.injective hmw
        subst this
        exact disjoint_left.1 hd hmO hwO
      · rw [annMap_of_K hm'] at hmw; exact hns m (hmw ▸ x₁_mem_sing)
      · rw [annMap_of_Kτ hm'] at hmw; exact hns m (hmw ▸ x₂_mem_sing)
    · exact Or.inl (annMap_of_K hm)
    · exact Or.inr (annMap_of_Kτ hm)
  -- the two neighbourhoods
  obtain ⟨U, hU, hKU, hd⟩ := exists_sepOpen hζ
  have hcl : IsClosed (c₁ D hζ '' {m | (m : Tor ζ) ∈ Uᶜ}) :=
    (isCompact_c₁_image D hζ hU.isClosed_compl.isCompact fun m hm hK => hm (hKU hK)).isClosed
  set N : Set (Y D hζ) := Subtype.val ⁻¹' (c₁ D hζ '' {m | (m : Tor ζ) ∈ Uᶜ})ᶜ with hN
  have hNo : IsOpen N := hcl.isOpen_compl.preimage continuous_subtype_val
  have hNx : xY D hζ ∈ N := fun ⟨m, _, he⟩ => c₁_ne_xBar D hζ m he
  have hNm : ∀ m : M₀ hζ, kY D hζ m ∈ N → (m : Tor ζ) ∈ U := fun m hm => by
    by_contra hc; exact hm ⟨⟨m, M₀_le hζ m.2⟩, hc, rfl⟩
  have hN₁ : b₁ D hζ '' N ∈ 𝓝 (x₁ D hζ) := ((isIsoEmbedding_b₁ D hζ).isOpenEmbedding.isOpenMap _ hNo).mem_nhds ⟨_, hNx, rfl⟩
  have hN₂ : b₂ D hζ '' N ∈ 𝓝 (x₂ D hζ) := ((isIsoEmbedding_b₂ D hζ).isOpenEmbedding.isOpenMap _ hNo).mem_nhds ⟨_, hNx, rfl⟩
  have hd₁ : ∀ m : M₀ hζ, torMap D hζ m ∈ b₁ D hζ '' N → (m : Tor ζ) ∈ U := by
    rintro m ⟨y, hy, he⟩
    have := (isIsoEmbedding_b₁ D hζ).isOpenEmbedding.injective he
    subst this; exact hNm m hy
  have hd₂ : ∀ m : M₀ hζ, torMap D hζ m ∈ b₂ D hζ '' N → (m : Tor ζ) ∈ swap '' U := by
    rintro m ⟨y, hy, he⟩
    have h1 : torMap D hζ m = b₂ D hζ (kY D hζ (σ hζ m)) := TauDouble.ι₁_k m
    rw [h1] at he
    have := (isIsoEmbedding_b₂ D hζ).isOpenEmbedding.injective he
    subst this
    exact ⟨_, hNm _ hy, swap_swap _⟩
  have hUτ : IsOpen (swap '' U) := by
    have : swap '' U = swap ⁻¹' U := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; show swap (swap y) ∈ U; rwa [swap_swap]
      · intro hx; exact ⟨swap x, hx, swap_swap x⟩
    rw [this]; exact hU.preimage continuous_swap
  have hKτU : Kτ ζ ⊆ swap '' U := by rw [← swap_image_K_baseU]; exact image_mono hKU
  refine continuous_iff_continuousAt.2 fun w₀ => ?_
  rcases mT_cases hζ w₀ with hm | hm | hm
  · -- a point of the torus
    have h1 : ContinuousAt (fun w : (fun w : ℝ × ℝ => mT ζ w.1 w.2) ⁻¹' (M₀ hζ) => torMap D hζ ⟨mT ζ w.1.1 w.1.2, w.2⟩) ⟨w₀, hm⟩ :=
      (isOpenEmbedding_torMap.continuous.comp ((hmc.comp continuous_subtype_val).subtype_mk _)).continuousAt
    have hop : IsOpen ((fun w : ℝ × ℝ => mT ζ w.1 w.2) ⁻¹' (M₀ hζ)) := (M₀ hζ).isOpen.preimage hmc
    rw [← hop.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨w₀, hm⟩ : (fun w : ℝ × ℝ => mT ζ w.1 w.2) ⁻¹' (M₀ hζ)))]
    exact h1.congr (Eventually.of_forall fun w => (annMap_of_mem w.2).symm)
  · have hw₀ : mT ζ w₀.1 w₀.2 ∉ M₀ hζ := fun h' => h' (Or.inl hm)
    show Tendsto _ _ (𝓝 (annMap D hζ w₀))
    rw [annMap_of_K hm]
    refine le_nhds_of_unique_clusterPt fun q hq => (hsing w₀ hw₀ q hq).resolve_right ?_
    rintro rfl
    obtain ⟨w, hw, hwU⟩ := ((MapClusterPt.frequently hq hN₂).and_eventually (hmc.continuousAt.eventually_mem (hU.mem_nhds (hKU hm)))).exists
    rcases mT_cases hζ w with hm' | hm' | hm'
    · rw [annMap_of_mem hm'] at hw
      exact disjoint_left.1 hd hwU (hd₂ _ hw)
    · rw [annMap_of_K hm'] at hw
      obtain ⟨y, -, he⟩ := hw
      exact b₁_ne_b₂ D hζ (xY_notMem_range D hζ) y he.symm
    · exact disjoint_left.1 hd hwU (hKτU hm')
  · have hw₀ : mT ζ w₀.1 w₀.2 ∉ M₀ hζ := fun h' => h' (Or.inr hm)
    show Tendsto _ _ (𝓝 (annMap D hζ w₀))
    rw [annMap_of_Kτ hm]
    refine le_nhds_of_unique_clusterPt fun q hq => (hsing w₀ hw₀ q hq).resolve_left ?_
    rintro rfl
    obtain ⟨w, hw, hwU⟩ := ((MapClusterPt.frequently hq hN₁).and_eventually (hmc.continuousAt.eventually_mem (hUτ.mem_nhds (hKτU hm)))).exists
    rcases mT_cases hζ w with hm' | hm' | hm'
    · rw [annMap_of_mem hm'] at hw
      exact disjoint_left.1 hd (hd₁ _ hw) hwU
    · exact disjoint_left.1 hd (hKU hm') hwU
    · rw [annMap_of_Kτ hm'] at hw
      obtain ⟨y, hy, he⟩ := hw
      by_cases hyr : y ∈ range (kY D hζ)
      · obtain ⟨m, rfl⟩ := hyr
        have he' : torMap D hζ m = x₂ D hζ := he
        exact hns m (he' ▸ x₂_mem_sing)
      · exact b₁_ne_b₂ D hζ hyr _ he

/-- **The closure of the past region of `S̄₂` is a closed annulus**, with the two past circles as ends. -/
theorem exists_annulus (h : Assembled D hζ l Ψ) (hl : l < -Real.tanh (ζ / 4)) : ∃ e : AddCircle (2 * ζ) × ℝ → SbarSpace D hζ, Continuous e ∧
    (∀ z, ∀ v ∈ Icc (0 : ℝ) 1, e (z, v) ∈ closure ((Sbar D hζ).hypPart false)) ∧ (∀ x ∈ closure ((Sbar D hζ).hypPart false), ∃ z, ∃ v ∈ Icc (0 : ℝ) 1, e (z, v) = x) ∧
    (∀ z z', ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, e (z, v) = e (z', v') → z = z' ∧ v = v') ∧
    ∀ i z, ∀ v ∈ Icc (0 : ℝ) 1, e (z, v) ∈ circOf Ψ i false ↔ v = endv i := by
  have hc := continuous_annMap h hl
  have hper : ∀ v : ℝ, Function.Periodic (fun f => annMap D hζ (f, 1 - 2 * v)) (2 * ζ) := fun v f => by
    show annMap D hζ (f + 2 * ζ, 1 - 2 * v) = annMap D hζ (f, 1 - 2 * v)
    rw [annMap_cut (f + 2 * ζ, _), annMap_cut (f, _)]
    exact ((annMap_eq_iff h (cut_mem _) (cut_mem _)).2 ⟨⟨1, by push_cast; ring⟩, rfl⟩).symm
  let e : AddCircle (2 * ζ) × ℝ → SbarSpace D hζ := fun q => (hper q.2).lift q.1
  have he : ∀ (f v : ℝ), e ((f : AddCircle (2 * ζ)), v) = annMap D hζ (f, 1 - 2 * v) := fun f v => (hper v).lift_coe f
  have hq : IsQuotientMap (Prod.map ((↑) : ℝ → AddCircle (2 * ζ)) (id : ℝ → ℝ)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hec : Continuous e := by
    rw [hq.continuous_iff]
    have : e ∘ Prod.map ((↑) : ℝ → AddCircle (2 * ζ)) (id : ℝ → ℝ) = fun w => annMap D hζ (w.1, 1 - 2 * w.2) := funext fun w => he w.1 w.2
    rw [this]; exact hc.comp (by fun_prop)
  have hvm : ∀ v ∈ Icc (0 : ℝ) 1, 1 - 2 * v ∈ Icc (-1 : ℝ) 1 := fun v hv => ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hinj : ∀ z z', ∀ v ∈ Icc (0 : ℝ) 1, ∀ v' ∈ Icc (0 : ℝ) 1, e (z, v) = e (z', v') → z = z' ∧ v = v' := fun z z' v hv v' hv' h' => by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨f', rfl⟩ := QuotientAddGroup.mk_surjective z'
    have h1 : annMap D hζ (f, 1 - 2 * v) = annMap D hζ (f', 1 - 2 * v') := by rw [← he, ← he]; exact h'
    obtain ⟨⟨n, hn⟩, h2⟩ := (annMap_eq_iff h (hvm v hv) (hvm v' hv')).1 h1
    refine ⟨?_, by linarith⟩
    show (f : AddCircle (2 * ζ)) = (f' : AddCircle (2 * ζ))
    rw [hn, AddCircle.coe_add, left_eq_add, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by rw [zsmul_eq_mul]⟩
  -- the two ends
  have hend : ∀ i z, e (z, endv i) ∈ circOf Ψ i false := fun i z => by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective z
    have h1 : e ((f : AddCircle (2 * ζ)), endv i) = annMap D hζ (f, 1 - 2 * endv i) := he f _
    show e ((f : AddCircle (2 * ζ)), endv i) ∈ _
    rw [h1]
    cases i
    · rw [show 1 - 2 * endv false = 1 by norm_num [endv]]; exact annMap_mem_circ_false h f
    · rw [show 1 - 2 * endv true = -1 by norm_num [endv]]; exact annMap_mem_circ_true h f
  have hsurj : ∀ x ∈ closure ((Sbar D hζ).hypPart false), ∃ z, ∃ v ∈ Icc (0 : ℝ) 1, e (z, v) = x := fun x hx => by
    obtain ⟨f, v, hv, rfl⟩ := annMap_surj h hl hx
    refine ⟨f, (1 - v) / 2, ⟨by linarith [hv.2], by linarith [hv.1]⟩, ?_⟩
    rw [he]; congr 2; ring
  refine ⟨e, hec, fun z v hv => ?_, hsurj, hinj, fun i z v hv => ⟨fun h1 => ?_, fun h1 => h1 ▸ hend i z⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective z
    show e ((f : AddCircle (2 * ζ)), v) ∈ _
    rw [he]; exact annMap_mem_closure h hl _
  · -- every point of the circle is an end
    have key : ∀ x ∈ circOf Ψ i false, ∃ z, e (z, endv i) = x := fun x hx => by
      have hx' : ∃ f, annMap D hζ (f, 1 - 2 * endv i) = x := by
        have h0 : ∀ v, mT ζ 0 v = mT ζ ((0 : ℤ) * (2 * ζ)) v := fun v => by rw [Int.cast_zero, zero_mul]
        cases i
        · rw [show 1 - 2 * endv false = 1 by norm_num [endv]]
          rcases (mem_circ_false h).1 hx with rfl | ⟨s, hm, rfl⟩
          · exact ⟨0, annMap_of_Kτ (by show mT ζ 0 1 ∈ _; rw [h0]; exact mT_mem_Kτ 0)⟩
          · exact ⟨-s, annMap_of_mem _⟩
        · rw [show 1 - 2 * endv true = -1 by norm_num [endv]]
          rcases (mem_circ_true h).1 hx with rfl | ⟨s, hm, rfl⟩
          · exact ⟨0, annMap_of_K (by show mT ζ 0 (-1) ∈ _; rw [h0]; exact mT_mem_K 0)⟩
          · exact ⟨s, annMap_of_mem _⟩
      obtain ⟨f, hf⟩ := hx'
      exact ⟨f, by rw [he]; exact hf⟩
    obtain ⟨z', hz'⟩ := key _ h1
    exact (hinj _ _ _ hv _ (endv_mem i) hz'.symm).2

end Closure

end PartQ

/-! ## 14. The sphere, and the theorem in the literal reading -/

section PartR

section Main

open GX.AnnulusIso GX.HyphypNonPositive PosposBothAssembly

/-- **A sphere positive in the literal reading, with two future hyperbolic regions**: `B` is a closed connected causal singular HS-surface homeomorphic to the sphere, `IsPositive` and not `IsPositiveGlue`; one past hyperbolic region, an open annulus; two future ones, open discs, each with a point of cone angle `θ`; two de Sitter regions, open annuli; no singular point in `dS²(Σ)`. -/
structure IsLiteralSphere {X : Type} [TopologicalSpace X] (B : SingularHSStructure X) (θ : ℝ) : Prop where
  sphere : Nonempty (X ≃ₜ Sph2)
  surface : IsClosedCausalHSSurface B
  positive : B.IsPositive
  notGlue : ¬ B.IsPositiveGlue
  past : ∃ H, B.hypRegions false = {H} ∧ IsOpenAnnulus H
  future : ∃ H₁ H₂, H₁ ≠ H₂ ∧ B.hypRegions true = {H₁, H₂} ∧ IsOpenDisk H₁ ∧ IsOpenDisk H₂
  deSitter : ∃ T₁ T₂, T₁ ≠ T₂ ∧ B.dsRegions = {T₁, T₂} ∧ IsOpenAnnulus T₁ ∧ IsOpenAnnulus T₂
  cone : ∀ H ∈ B.hypRegions true, ∃ x ∈ H, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), B.IsApexLink x C ∧ C.pt ∈ HS.piece 2 .hypPlus ∧ C.coneAngle = θ
  regular_ds : B.dsPart ∩ B.sing = ∅

section Double

open PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU} {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ}
  {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}

theorem annulus_image {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (K : OpenPartialHomeomorph M N) {U : Set M} {Y : Type} [TopologicalSpace Y] (hU : U ⊆ K.source) (h : IsOpen U ∧ Nonempty (U ≃ₜ Y)) :
    IsOpen (K '' U) ∧ Nonempty ((K '' U : Set N) ≃ₜ Y) :=
  ⟨K.isOpen_image_of_subset_source h.1 hU, h.2.map fun e => (K.homeomorphOfImageSubsetSource hU rfl).symm.trans e⟩

/-- **The capped double is such a sphere.** -/
theorem exists_isLiteralSphere_of_assembled (h : Assembled D hζ l Ψ) (h1 : -(Real.tanh (ζ / 4))⁻¹ < l) (h2 : l < -Real.tanh (ζ / 4)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (B : SingularHSStructure X), IsLiteralSphere B (coneθ ζ l) := by
  have hθ := coneθ_mem hζ h1 h2
  have hl0 : l < 0 := by
    have : 0 < Real.tanh (ζ / 4) := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    linarith
  obtain ⟨L', _, C', Δ, T', Hm', Hp', Cm', Cp', hp, hC', hB, hP⟩ := exists_model hθ.1
  haveI := C'.nonempty
  choose φ hφ using exists_iso_model h h1 h2 Δ hp hC' hP
  have hcap := capData h h2 Δ hp hP hφ
  obtain ⟨Φ, hΦ, X, _, hX, B, J, K, hBK⟩ := hcap.exists_capped
  have H : Capped (Sbar D hζ) Δ.suspStructure (dsReg Ψ) (fun i => circOf Ψ i false) (fun i => circOf Ψ i true) ((Sbar D hζ).hypPart false) ((Sbar D hζ).hypPart true) T' Cm' Cp' Hm' Hp' φ Φ B J K :=
    ⟨hcap, fun i => (hΦ i).1, fun i => (hΦ i).2.1, fun i => (hΦ i).2.2, hX, hBK⟩
  have hR := hcap.ringM
  have hR' := hcap.ringN
  have hcausal := h.isCausal_iff.2 h2
  obtain ⟨r1, ⟨r2, r2'⟩, r3, r3'⟩ := H.regions
  -- the sphere
  obtain ⟨e, he, e1, e2, e3, e4⟩ := exists_annulus h h2
  have h2ζ : (2 * ζ) ≠ 0 := by linarith
  have hsph := H.sphere hp hP (AddCircle.homeomorphCircle h2ζ) he e1 e2 e3 e4
  -- the north pole of the model
  have hN : BiSusp.north L' ∈ Hp' := by rw [← hR'.hp]; exact Or.inr ⟨L', inferInstance, C', Δ.isApexLink_north, hp⟩
  have hS : BiSusp.south L' ∈ Hm' := by
    rw [← hR'.hm]
    refine Or.inr ⟨L', inferInstance, C'.antipode, Δ.isApexLink_south, ?_⟩
    show -C'.pt ∈ HS.piece 2 .hypMinus
    exact HS.neg_mem_hypMinus_iff.2 hp
  have hCpos : C'.IsPositive := by
    by_cases hreg : C'.IsRegular
    · exact hreg.isPositive
    · exact (GammaLinkCircle.isPositive_iff_of_timelike (minkQ_lt_zero_of_mem_hypPiece (b := true) hp) hreg).2 (by rw [hC']; exact hθ.2)
  have hdsreg : B.dsPart ∩ B.sing = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have key : ∀ i, z ∈ J '' dsReg Ψ i → False := fun i hz' => by
      obtain ⟨x, hx, rfl⟩ := hz'
      have := (H.capped.iso_J.1 x (H.J_src (H.T_keep i hx))).1 hz.2
      have h' : x ∈ dsReg Ψ i ∩ (Sbar D hζ).sing := ⟨hx, this⟩
      rw [dsReg_disjoint_sing h i] at h'; exact h'
    have h' := hz.1
    rw [H.dsPart] at h'
    exact h'.elim (key _) (key _)
  refine ⟨X, _, B, ⟨hsph, ⟨H.isSingularHSSurface h.isSingularHSSurface hB.surface, H.compactSpace, H.connectedSpace, H.isCausal hcausal hB.causal⟩, ?_, ?_, ?_, ?_, ?_, ?_, hdsreg⟩⟩
  · refine H.isPositive (fun x _ hx => h.isPositive_iff.2 hl0 x hx) fun y hy hys => ?_
    have hyN : y = BiSusp.north L' := by
      rcases hys with hy0 | hyπ
      · exact BiSusp.eq_north_of_ht hy0
      · rw [BiSusp.eq_south_of_ht hyπ] at hy
        exact (H.Hp'_keep hy (subset_closure hS)).elim
    rw [hyN]
    exact ⟨L', inferInstance, C', Δ.isApexLink_north, hCpos⟩
  · intro hg
    have hx : x₁ D hζ ∈ closure ((Sbar D hζ).hypPart false) := hR.Cm_sub_cl true ((mem_circ_true h).2 (Or.inl rfl))
    have hxs := (H.capped.iso_J.1 _ (H.J_src (H.Hm_keep hx))).2 (x₁_mem_sing (D := D) (hζ := hζ))
    obtain ⟨L₁, _, C₁, hC₁, hpos⟩ := H.isPositiveGlueAt hx (hg _ hxs)
    obtain ⟨b, hb⟩ := ((h.not_isBTZLike _ x₁_mem_sing L₁ _ C₁).1 hC₁).1
    have := (positive_iff_of_lightlike (GammaLinkCircle.hasType_iff.2 hb)).1.1 hpos
    rw [decide_eq_true hl0] at this
    cases this
  · exact ⟨_, r1, annulus_image J (fun x hx => H.J_src (H.Hm_keep (subset_closure hx))) ⟨hR.isOpen_Hm, (h.hypRegions_eq false).2.2.2⟩⟩
  · have hd : ∀ i, IsOpenDisk (K i '' Hp') := fun i => annulus_image (K i) (fun y hy => H.K_src i (H.Hp'_keep (subset_closure hy))) hP.disc_future
    exact ⟨_, _, r2', r2, hd _, hd _⟩
  · have hd : ∀ i, IsOpenAnnulus (J '' dsReg Ψ i) := fun i => by
      rw [H.image_T]; exact annulus_image (K i) (fun y hy => H.K_src i (H.T'_keep hy)) hP.annulus
    exact ⟨_, _, r3', r3, hd _, hd _⟩
  · have key : ∀ i, ∃ x ∈ K i '' Hp', ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), B.IsApexLink x C ∧ C.pt ∈ HS.piece 2 .hypPlus ∧ C.coneAngle = coneθ ζ l := fun i =>
      ⟨_, ⟨_, hN, rfl⟩, L', inferInstance, C', (ConeRecut.isApexLink_iff_of_isIso (H.capped.iso_K i) (H.K_src i (H.Hp'_keep (subset_closure hN))) C').2 Δ.isApexLink_north, hp, hC'⟩
    intro Y hY
    rw [r2] at hY
    rcases hY with rfl | rfl
    exacts [key true, key false]

end Double

/-- **Headline**: for `ζ > 0` and `−coth(ζ/4) < λ < −tanh(ζ/4)`, a sphere as in `IsLiteralSphere`, of cone angle `θ = 2 arccos(cosh(ζ/2) + λ sinh(ζ/2)) ∈ ]0, 2π[`. -/
theorem exists_isLiteralSphere {ζ l : ℝ} (hζ : 0 < ζ) (h1 : -(Real.tanh (ζ / 4))⁻¹ < l) (h2 : l < -Real.tanh (ζ / 4)) :
    coneθ ζ l ∈ Ioo 0 (2 * Real.pi) ∧ ∃ (X : Type) (_ : TopologicalSpace X) (B : SingularHSStructure X), IsLiteralSphere B (coneθ ζ l) := by
  have hl0 : l ≠ 0 := by
    have : 0 < Real.tanh (ζ / 4) := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)
    linarith
  obtain ⟨L, _, cs, hcs, hL, θ, E, Dv, g, -, -, -, -, D, Φ, Ψ, -, -, hA⟩ := pospos_both_assembly hζ hl0
  exact ⟨coneθ_mem hζ h1 h2, exists_isLiteralSphere_of_assembled hA h1 h2⟩

/-- **Every cone angle `θ ∈ ]0, 2π[` occurs.** -/
theorem exists_isLiteralSphere_angle {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) : ∃ (X : Type) (_ : TopologicalSpace X) (B : SingularHSStructure X), IsLiteralSphere B θ := by
  obtain ⟨l, h1, h2, h3⟩ := exists_coneθ_eq one_pos hθ
  exact h3 ▸ (exists_isLiteralSphere one_pos h1 h2).2

/-- **Instance** `ζ = 1`, `λ = −1`, cone angle `2 arccos(e^{−1/2})`. -/
theorem exists_isLiteralSphere_one : ∃ (X : Type) (_ : TopologicalSpace X) (B : SingularHSStructure X), IsLiteralSphere B (2 * Real.arccos (Real.exp (-(1 / 2)))) := by
  obtain ⟨h1, h2, h3⟩ := window_one
  have := (exists_isLiteralSphere one_pos h1 h2).2
  rwa [coneθ, h3] at this

section Consequences

variable {X : Type} [TopologicalSpace X] {B : SingularHSStructure X} {θ : ℝ}

/-- **The first sentence of the theorem fails**: there are two future hyperbolic regions. -/
theorem IsLiteralSphere.two_future (h : IsLiteralSphere B θ) : (B.hypRegions true).ncard = 2 ∧ ¬ B.AtMostOneHypRegion := by
  obtain ⟨H₁, H₂, hne, he, -, -⟩ := h.future
  refine ⟨by rw [he, Set.ncard_pair hne], fun h' => hne ?_⟩
  have := h' true
  rw [he] at this
  exact this (Or.inl rfl) (Or.inr rfl)

/-- **There is no BTZ-like point and no space-like one of degree `2`.** -/
theorem IsLiteralSphere.no_btz (h : IsLiteralSphere B θ) : (∀ x, ¬ B.IsBTZLikeAt x) ∧ LeafExtended.sTwo B = ∅ := by
  have key : ∀ x ∈ B.dsPart, x ∉ B.sing := fun x hx hs => by
    have h' : x ∈ B.dsPart ∩ B.sing := ⟨hx, hs⟩
    rw [h.regular_ds] at h'; exact h'
  refine ⟨fun x hx => key x (ThierryAssembly.mem_dsPart_of_isBTZLikeAt hx) ?_, eq_empty_of_forall_notMem fun x hx => key x (LeafExtended.sTwo_subset_dsPart hx) (LeafExtended.sTwo_subset_sing hx)⟩
  obtain ⟨L, _, C, hC, -⟩ := hx
  exact hC.mem_sing

/-- **None of the four situations holds**, in any of the three forms of the library. -/
theorem IsLiteralSphere.no_situation (h : IsLiteralSphere B θ) (i : Fin 4) :
    ¬ HyphypRegular.discSituation B i ∧ ¬ Thierry.printedSituation B i ∧ ¬ Thierry.inclusiveSituation B i := by
  obtain ⟨H₁, H₂, hne, he, -, -⟩ := h.future
  obtain ⟨H₀, h0, -⟩ := h.past
  obtain ⟨T₁, T₂, -, hT, -, -⟩ := h.deSitter
  have a1 : ∀ V, B.hypRegions true ≠ {V} := fun V hV => by
    have k1 : H₁ ∈ ({V} : Set (Set X)) := hV ▸ he ▸ Or.inl rfl
    have k2 : H₂ ∈ ({V} : Set (Set X)) := hV ▸ he ▸ Or.inr rfl
    exact hne (k1.trans k2.symm)
  have a2 : B.hypRegions true ≠ ∅ := fun h' => by have : H₁ ∈ (∅ : Set (Set X)) := h' ▸ he ▸ Or.inl rfl; exact this
  have a3 : B.hypRegions false ≠ ∅ := fun h' => by have : H₀ ∈ (∅ : Set (Set X)) := h' ▸ h0 ▸ rfl; exact this
  have a4 : B.dsRegions ≠ ∅ := fun h' => by have : T₁ ∈ (∅ : Set (Set X)) := h' ▸ hT ▸ Or.inl rfl; exact this
  have key : ¬ HyphypRegular.discSituation B i := by
    intro hi
    fin_cases i
    · obtain ⟨-, -, Vp, -, -, hV, -⟩ : B.ThierryRegular := hi
      exact a1 _ hV
    · obtain ⟨⟨h', -⟩ | ⟨h', -⟩, -⟩ : B.ThierryHoles := hi
      exacts [a2 h', a3 h']
    · obtain ⟨b, hb, -⟩ : B.ThierryBigBang := hi
      exact a4 hb
    · exact a2 (show ThierryAssembly.ThierryWhiteBlackOne B from hi).1
  refine ⟨key, fun hi => key (Thierry.discSituation_of_printed hi), fun hi => ?_⟩
  fin_cases i
  · exact key hi
  · exact key hi
  · exact key hi
  · exact a2 (show B.ThierryWhiteBlack from hi).1

end Consequences

/-- **The printed theorem with « positive » read as `IsPositive`, clause by clause, fails**: neither its first sentence nor its list of situations follows from « singular causal positive HS-surface, homeomorphic to the sphere ». The author does not mean this reading (OQ-179, DEC-388). -/
theorem literal_reading_fails : (¬ ∀ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M), IsSingularHSSurface M A → A.IsCausal → A.IsPositive → Nonempty (M ≃ₜ Sph2) → A.AtMostOneHypRegion) ∧
    ¬ ∀ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M), IsSingularHSSurface M A → A.IsCausal → A.IsPositive → Nonempty (M ≃ₜ Sph2) → ∃ i, Thierry.printedSituation A i := by
  obtain ⟨X, _, B, h⟩ := exists_isLiteralSphere_one
  exact ⟨fun h' => h.two_future.2 (h' X _ B h.surface.isSingularHSSurface h.surface.isCausal h.positive h.sphere),
    fun h' => by
      obtain ⟨i, hi⟩ := h' X _ B h.surface.isSingularHSSurface h.surface.isCausal h.positive h.sphere
      exact (h.no_situation i).2.1 hi⟩

end Main

end PartR

end GX.LiteralSphere
