import GX.BBS.HSConeRecut

/-!
# The circle of photons after the re-cut of a cone point of angle `≤ 2π`: `D` onto implies `D′` onto

Research target `T-bbs-cone-recut-circle` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 2, step 3, « The circle »), one step of a
proof on paper of `bbsprop:hypdegree0` (`papers/bbs/legacy/labeled/colI_v1.tex` l.1938–1944) which is not the printed one. **No label is marked** (SCOPE
(a)). 0 `sorry`, standard axioms only.

> Let $C$ be a circle of photons in $\Sigma$, and $H$ the hyperbolic region adjacent to $C$. […] Assume that $\bar{H}$ is not homeomorphic to the disk.
> Then, as a $\R\PP^1$-circle defined by the hyperbolic side, the circle $C$ is hyperbolic of degree 0. (l.1940–1943)
>
> the conformal boundary of $\HH^2$ is naturally $\R\PP^1$ and that hyperbolic isometries are restrictions of real projective transformations,
> $C$ inherits, as conformal boundary of $A_{H}$, a $\R\PP^1$-structure (l.1904–1905)
>
> For the appropriate choice of this glueing map, we obtain a new $\dS^2$-spacetime where $x$ has been replaced by a regular point: we call this process,
> well defined, \textit{regularization at $x$} (l.2080–2082)

`A′` is `A` re-cut at a cone point `x ∈ H` of angle `θ ≤ 2π` (`GX.ConeRecut.IsConeRecut`), along a sector that crosses the circle `Z`; `(E, D)` is a
hyperbolic-side pair for `Z`, `H`, `b` (`GX.HypExpDisc.IsHypSidePair`): `D` is a development of `Z` in `ℝP̃¹ = ℝ`, read on the side of `H`.

## Main declarations

* **Every hyperbolic-side pair, light-like points allowed** (§ 1–3). `exists_eq_comp`: two pairs `(E, D)`, `(E, D₂)` with the same `E` have `D₂ = γ ∘ D` for one
  `γ ∈ G̃`. `strictMono_or_strictAnti`. `existsUnique_holonomy`: `D (s + 1) = f (D s)` for one and only one `f ∈ G̃`. `surjective_iff_lt`: `D` increasing is
  onto iff `y < f y` for all `y`; `surjective_iff_ne`: `D` is onto iff `f` has no fixed point. A pair stays a pair composed with `G̃`
  (`isHypSidePair_smul`), translated by one period (`isHypSidePair_shift`), run backwards (`isHypSidePair_reverse`).
* **The angle at `X`** (§ 4). `exists_angle`: the point of `∂ℍ²_b` in the direction of angle `φ` is over `γ (φ/2π)`, one `γ ∈ G̃`, for both signs `b` and every frame.
* **The arc of the sector** (§ 5). `exists_arc`: `D (s φ) = q (φ/2π)` at the photon `E (s φ) = j (π/4, φ)`, one `q ∈ G̃`, `s` continuous. `mapsTo_sector`: `j` maps
  the part of the sector in `ℍ²_b` into `H`.
* **The theorem** (§ 7). `IsCircleRecut` lists the hypotheses. `IsCircleRecut.closure_subset`: `closure H ⊆ U`. `IsCircleRecut.mem_hypRegions`: `H` is a region of
  `A′` of sign `b`. **`IsCircleRecut.exists_surjective`**: there is a pair `(E, D′)` for `Z`, `H`, `b` and `A′` with `D′` onto if `D` is onto; `IsCircleRecut.surjective_of_pair`:
  so is every such pair. **`IsCircleRecut.circle_increasing`**: for `D` increasing, `D′ (s + 1) = ρ (f (D′ s))`, `ρ` conjugate to the lift `R̃(2π − θ)` of a
  rotation, `y ≤ ρ y < y + 1`; `IsCircleRecut.holonomy_conj`: the holonomy of every pair `(E, D₂)` for `A′` is conjugate to `ρ f`.
  `IsCircleRecut.exists_pair_of_strictMono` and `IsCircleRecut.exists_pair_of_strictAnti` give `ρ = q R̃(±(2π − θ)) q⁻¹` with the `q` of the arc. `IsCircleRecut.holonomy_two_pi`:
  for `θ = 2π` the holonomy is `f`.
* **Instance** (§ 8). `instance_elliptic`: the suspension of an elliptic circle, every cone angle `θ ∈ ]0, 2π]`, both signs `b`: all the hypotheses at once, `f = R̃(θ)`,
  after the re-cut `f′ = δ`; for `θ = π`, `f y = y + 1/2` (`rot_pi_apply`).

## Hypothesis checklist

| roadmap (T-bbs-cone-recut-circle) | here |
|---|---|
| « `A`, `x`, `X`, `I ⊂ I′`, `t₁ < t₂`, `j`, `U`, `A′` as produced by T-bbs-cone-recut from an `IsSingularHSSurface M A` » | ✓ `isSurface`, `mem_hyp`, `lt_a`, `lt_b`, `lt_b'`, `arc_lt`, `t₁_lt_t₂`, `t₂_lt`, `isHSMap`, `injOn`, `recut`; « `j` tends to `x` at `X` » is not asked |
| « `x ∈ H ∈ A.hypRegions b` » | ✓ `mem_H`, `mem_regions` |
| « `closure H` compact » | not a hypothesis |
| « `θ ≤ 2π` the cone angle at `x` » | ✓ `θ_le`; `θ` is the number in `IsConeRecut`: no link at `x` is asked |
| « `π/4 < t₁ < 3π/4` » | ✓ `lt_t₁`, `t₁_lt` |
| « `j(S(I′, t₂)) ∩ Z = j(S(I′, t₂) ∩ ∂ℍ²_b)` an arc containing the photon `z = E a` » | ⚠ weakened to `j(S(I′, t₂) ∩ ∂ℍ²_b) ⊆ Z`, `arc_subset`; the clause gives it, `arc_subset_of_inter_eq` |
| « `(E, D)` a hyperbolic-side pair for `Z`, `H`, `b` » | ✓ carried, `D` increasing or decreasing |
| compact, connected, positive, causal (l.1862) | not hypotheses |

## SCOPE (disclosed)

* **(a) What is missing from `bbsprop:hypdegree0`.** The sector and `j` are hypotheses (at a first cone point `GX.HypFirstCone.first_cone` gives them, and `GX.HypFirstCone.IsFirstCone.exists_isConeRecut` the re-cut), and the induction on the cone points is in `GX.BBS.HSHypDegreeZero`. Nothing here says that `H` is a disc.
* **(b) `U` and `M`.** `A′` is a structure on the subtype `U`: « the pair `(E, D′)` for `Z`, `H` » is `(E′, D′)` with `E′ : ℝ → U` equal to `E` in `M`, for the preimages of `Z` and `H` in `U`.
* **(c) « `f′` conjugate in `G̃` to `ρ f` ».** For the pair built here `f′ = ρ f`; the conjugation is for the other pairs, `holonomy_conj`. « `ρ` the lift of a rotation of angle `2π − θ` » is
  `GX.GTilde.IsRotLift (2π − θ) ρ`: `ρ = q R̃(2π − θ) q⁻¹`, `R̃(φ) t = t + φ/2π`. When `D` decreases the angle is `−(2π − θ)` and `y − 1 < ρ y ≤ y`: the bounds are proved for the inverse,
  `rot_conj_bounds`, and not restated.
* **(d) The two senses.** `exists_angle` excludes that increasing angles decrease in `ℝP̃¹`: a `GX.TFrame` is given by an element of `SO₀(1,2)`. So `D` increases when `Z` is run along increasing angles; the other
  sense is the pair run backwards.
* **(e) Light-like points on `Z`** are allowed off the sector: `IsHypSidePair` does not ask `E a` to be regular. The photons of the sector are regular, since `j` is an HS-map there. No instance with a light-like
  point on `Z` is given here; hyperbolic-side pairs through light-like points are in `GX.BBS.HSLightlikeSides`.
* **(f) The converse** « `D′` onto implies `D` onto » is not claimed.
* **(g)** Nothing printed is refuted, and OQ-175, OQ-176, OQ-179 and OQ-187, answered since (DEC-340, DEC-388), are not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSConeRecut` and through it on `GX.BBS.HSHypExpDisc`; `closure_subset` and `mem_hypRegions` are
adapted from proofs compiled in the audit of T-bbs-cone-recut; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology
open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt continuous_bdPt bdPt_mem bdPt_mem_closure closure_hyp
  smul_mem_closure_iff isOpen_hyp germ_of_frequently lorentz_eq_of_arc)
open GX.ConeRecut (IsConeRecut pol sector sg hgt)

namespace GX.ConeRecutCircle

/-! ## 1. Two developments of one arc -/

section Lifts

variable {b : Bool}

/-- The element of `SO₀(1,2)` under `γ ∈ G̃`. -/
def lor (γ : GTilde) : Causal.Flat.lorentz 2 := pslEquivLorentz (GTilde.toPSL γ)

theorem lor_mul (γ γ' : GTilde) : lor (γ * γ') = lor γ * lor γ' := by rw [lor, map_mul, map_mul]; rfl

theorem lor_inv (γ : GTilde) : lor γ⁻¹ = (lor γ)⁻¹ := by rw [lor, map_inv, map_inv]; rfl

theorem lor_surjective : Function.Surjective lor := fun g => by
  obtain ⟨γ, hγ⟩ := GTilde.toPSL_surjective (pslEquivLorentz.symm g)
  exact ⟨γ, by rw [lor, hγ, MulEquiv.apply_symm_apply]⟩

theorem bdPt_apply (b : Bool) (γ : GTilde) (y : ℝ) : bdPt b (γ y) = lor γ • bdPt b y := by
  rw [bdPt, GTilde.proj_apply, bdPt, smul_rp1ToBd, lor, MulEquiv.symm_apply_apply]

theorem bdPt_add_int (b : Bool) (y : ℝ) (n : ℤ) : bdPt b (y + n) = bdPt b y := by
  rw [bdPt, RP1.proj_add_int, bdPt]

/-- Two continuous lifts to `ℝP̃¹` of arcs of `∂ℍ²_b` that correspond by one `g ∈ SO₀(1,2)` near a point
correspond there by one `γ ∈ G̃` over `g`. -/
theorem exists_germ_lift {D₁ D₂ : ℝ → ℝ} (h₁ : Continuous D₁) (h₂ : Continuous D₂) {a : ℝ}
    {g : Causal.Flat.lorentz 2} (h : ∀ᶠ s in 𝓝 a, bdPt b (D₁ s) = g • bdPt b (D₂ s)) :
    ∃ γ : GTilde, lor γ = g ∧ ∀ᶠ s in 𝓝 a, D₁ s = γ (D₂ s) := by
  obtain ⟨γ₀, rfl⟩ := lor_surjective g
  have hn : ∀ᶠ s in 𝓝 a, ∃ n : ℤ, D₁ s - γ₀ (D₂ s) = n := by
    filter_upwards [h] with s hs
    rw [← bdPt_apply] at hs
    exact HypExpDisc.bdPt_eq_iff.1 hs
  obtain ⟨n, hna⟩ := hn.self_of_nhds
  have hc : Continuous fun s => D₁ s - γ₀ (D₂ s) - n :=
    (h₁.sub ((GTilde.continuous γ₀).comp h₂)).sub continuous_const
  have hsmall : ∀ᶠ s in 𝓝 a, |D₁ s - γ₀ (D₂ s) - n| < 1 := by
    refine (continuous_abs.comp hc).continuousAt.eventually (isOpen_Iio.mem_nhds ?_)
    show |D₁ a - γ₀ (D₂ a) - n| < 1
    rw [hna, sub_self, abs_zero]; exact one_pos
  refine ⟨GTilde.delta ^ n * γ₀, ?_, ?_⟩
  · rw [lor, map_mul, map_zpow, GTilde.toPSL_delta, one_zpow, one_mul]; rfl
  · filter_upwards [hn, hsmall] with s ⟨m, hm⟩ hs
    rw [hm, ← Int.cast_sub] at hs
    have := AnnulusFullTurn.int_eq_zero_of_abs hs
    rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, ← show m = n by omega, ← hm]; ring

/-- The elements of `G̃` of `exists_germ_lift` at the points of a connected set are one element. -/
theorem exists_forall_germ {D₁ D₂ : ℝ → ℝ} (hO : IsOpenMap D₂) {W : Set ℝ} (hW : IsPreconnected W)
    (h : ∀ w ∈ W, ∃ γ : GTilde, ∀ᶠ s in 𝓝 w, D₁ s = γ (D₂ s)) {w₀ : ℝ} (hw₀ : w₀ ∈ W) :
    ∃ γ : GTilde, ∀ w ∈ W, ∀ᶠ s in 𝓝 w, D₁ s = γ (D₂ s) := by
  refine ConeRecut.exists_const_of_isPreconnected hW (P := fun (γ : GTilde) w => ∀ᶠ s in 𝓝 w, D₁ s = γ (D₂ s))
    (fun γ w _ hw => nhdsWithin_le_nhds (eventually_eventually_nhds.2 hw)) h (fun γ γ' w w' h1 h2 h3 => ?_) hw₀
  obtain ⟨V, hV, hVo, hwV⟩ := eventually_nhds_iff.1 (h1.and h2)
  obtain rfl : γ = γ' := GTilde.eq_of_eqOn (hO V hVo) ⟨_, mem_image_of_mem _ hwV⟩ (by
    rintro _ ⟨s, hs, rfl⟩
    rw [← (hV s hs).1, ← (hV s hs).2])
  exact h3

end Lifts

/-! ## 2. Side maps and pairs under changes of the parameters -/

section Pairs

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {E E₂ : ℝ → M} {D D₂ : ℝ → ℝ} {a : ℝ} {N N' : Set (HS 2)} {k k' j : HS 2 → M}

/-- An HS-map composed with an element of `SO₀(1,2)`. -/
theorem isHSMap_comp_smul {S : Set (HS 2)} (h : IsHSMap A S j) (hS : IsOpen S) (g : Causal.Flat.lorentz 2) :
    IsHSMap A ((fun σ : HS 2 => g • σ) ⁻¹' S) fun σ => j (g • σ) := by
  have hc : Continuous fun σ : HS 2 => g • σ := continuous_const_smul g
  refine ⟨h.1.comp hc.continuousOn fun _ hσ => hσ, fun σ hσ => ⟨(h.2 _ hσ).1, fun e he hσe => ?_⟩⟩
  obtain ⟨G, hG⟩ := h.reading hS hσ he hσe
  refine ⟨G * g, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hc.continuousAt.eventually hG] with σ' h1
  rw [h1, mul_smul]

/-- A side map for `D` composed with an element of `G̃` is a side map for `γ ∘ D`. -/
theorem isSideMap_smul (h : IsSideMap A H b E D a N k) (γ : GTilde) (hD : ∀ᶠ s in 𝓝 a, D₂ s = γ (D s)) :
    IsSideMap A H b E D₂ a ((fun σ : HS 2 => (lor γ)⁻¹ • σ) ⁻¹' N) fun σ => k ((lor γ)⁻¹ • σ) := by
  have hc : Continuous fun σ : HS 2 => (lor γ)⁻¹ • σ := continuous_const_smul _
  have hb : ∀ {s}, D₂ s = γ (D s) → (lor γ)⁻¹ • bdPt b (D₂ s) = bdPt b (D s) := fun {s} hs => by
    rw [hs, bdPt_apply, inv_smul_smul]
  have hcl : MapsTo (fun σ : HS 2 => (lor γ)⁻¹ • σ) ((fun σ : HS 2 => (lor γ)⁻¹ • σ) ⁻¹' N ∩
      closure (HS.piece 2 (hypPiece b))) (N ∩ closure (HS.piece 2 (hypPiece b))) := fun σ hσ =>
    ⟨hσ.1, (smul_mem_closure_iff _).2 hσ.2⟩
  have hset : (fun σ : HS 2 => (lor γ)⁻¹ • σ) ⁻¹' (N ∩ HS.piece 2 (hypPiece b)) =
      (fun σ : HS 2 => (lor γ)⁻¹ • σ) ⁻¹' N ∩ HS.piece 2 (hypPiece b) := by
    ext σ; exact and_congr_right fun _ => HS.smul_mem_piece_iff _
  refine ⟨h.isOpen.preimage hc, ?_, h.cont.comp hc.continuousOn hcl, fun σ hσ τ hτ hst => ?_, ?_, fun σ hσ => ?_, ?_⟩
  · show (lor γ)⁻¹ • bdPt b (D₂ a) ∈ N
    rw [hb hD.self_of_nhds]; exact h.mem
  · exact smul_left_cancel _ (h.inj (hcl hσ) (hcl hτ) hst)
  · rw [← hset]; exact isHSMap_comp_smul h.hs (h.isOpen.inter (isOpen_hyp b)) _
  · exact h.maps ⟨hσ.1, (HS.smul_mem_piece_iff _).2 hσ.2⟩
  · filter_upwards [hD, h.eq] with s h1 h2
    show k ((lor γ)⁻¹ • bdPt b (D₂ s)) = E s
    rw [hb h1]; exact h2

/-- A side map after a change `φ` of the parameter. -/
theorem isSideMap_reparam {φ : ℝ → ℝ} {c : ℝ} (hφ : ContinuousAt φ c) (h : IsSideMap A H b E D (φ c) N k)
    (hE : ∀ᶠ s in 𝓝 c, E₂ s = E (φ s)) (hD : ∀ᶠ s in 𝓝 c, D₂ s = D (φ s)) : IsSideMap A H b E₂ D₂ c N k :=
  ⟨h.isOpen, by rw [hD.self_of_nhds]; exact h.mem, h.cont, h.inj, h.hs, h.maps, by
    filter_upwards [hE, hD, hφ.eventually h.eq] with s h1 h2 h3
    rw [h1, h2]; exact h3⟩

/-- `(E, γ ∘ D)` is a hyperbolic-side pair with `(E, D)`, for every `γ ∈ G̃`. -/
theorem isHypSidePair_smul (h : IsHypSidePair A Z H b E D) (γ : GTilde) :
    IsHypSidePair A Z H b E fun s => γ (D s) :=
  ⟨h.contE, h.range, h.fiber, (GTilde.continuous γ).comp h.contD, fun a => by
    obtain ⟨N, k, hk⟩ := h.side a
    exact ⟨_, _, isSideMap_smul hk γ (Eventually.of_forall fun _ => rfl)⟩⟩

theorem apply_add_int (h : IsHypSidePair A Z H b E D) (s : ℝ) (n : ℤ) : E (s + n) = E s :=
  (h.fiber _ _).2 ⟨n, by ring⟩

/-- The translate of a pair by one period. -/
theorem isHypSidePair_shift (h : IsHypSidePair A Z H b E D) : IsHypSidePair A Z H b E fun s => D (s + 1) := by
  refine ⟨h.contE, h.range, h.fiber, h.contD.comp (continuous_id.add continuous_const), fun a => ?_⟩
  obtain ⟨N, k, hk⟩ := h.side (a + 1)
  refine ⟨N, k, isSideMap_reparam (φ := fun s => s + 1) (by fun_prop) hk (Eventually.of_forall fun s => ?_)
    (Eventually.of_forall fun _ => rfl)⟩
  have := apply_add_int h s 1
  rw [Int.cast_one] at this; exact this.symm

/-- The pair run backwards. -/
theorem isHypSidePair_reverse (h : IsHypSidePair A Z H b E D) :
    IsHypSidePair A Z H b (fun s => E (-s)) fun s => D (-s) := by
  refine ⟨h.contE.comp continuous_neg, ?_, fun s t => ?_, h.contD.comp continuous_neg, fun a => ?_⟩
  · rw [← h.range]; exact neg_surjective.range_comp E
  · rw [h.fiber]
    exact ⟨fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩, fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩⟩
  · obtain ⟨N, k, hk⟩ := h.side (-a)
    exact ⟨N, k, isSideMap_reparam (φ := fun s => -s) (by fun_prop) hk (Eventually.of_forall fun s => rfl)
      (Eventually.of_forall fun _ => rfl)⟩

/-- Two side maps, for two developments, at a regular photon: one `g ∈ SO₀(1,2)` compares both the
developments and the maps. -/
theorem exists_smul_of_regular (hc : Continuous D) (hc₂ : Continuous D₂) (hk : IsSideMap A H b E D a N k)
    (hk' : IsSideMap A H b E D₂ a N' k') (hs : E a ∉ A.sing) : ∃ g : Causal.Flat.lorentz 2,
      (∀ᶠ s in 𝓝 a, bdPt b (D₂ s) = g • bdPt b (D s)) ∧
      k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D a)] fun σ => k' (g • σ) := by
  obtain ⟨e, he, hae⟩ := A.exists_chart hs
  obtain ⟨W, hWo, hwW, -, -, G, hG⟩ := hk.exists_chart_eq he hae univ_mem
  obtain ⟨W', hWo', hwW', -, -, G', hG'⟩ := hk'.exists_chart_eq he hae univ_mem
  have h1 : ∀ᶠ s in 𝓝 a, bdPt b (D₂ s) = (G'⁻¹ * G) • bdPt b (D s) := by
    filter_upwards [hk.eq, hk'.eq, ((continuous_bdPt b).comp hc).continuousAt.preimage_mem_nhds (hWo.mem_nhds hwW),
      ((continuous_bdPt b).comp hc₂).continuousAt.preimage_mem_nhds (hWo'.mem_nhds hwW')] with s h1 h2 h3 h4
    rw [mul_smul, eq_inv_smul_iff]
    exact ((hG' _ ⟨h4, bdPt_mem_closure b _⟩).2.symm.trans (congrArg e (h2.trans h1.symm))).trans
      (hG _ ⟨h3, bdPt_mem_closure b _⟩).2
  refine ⟨G'⁻¹ * G, h1, ?_⟩
  have hgc : Continuous fun σ : HS 2 => (G'⁻¹ * G) • σ := continuous_const_smul _
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hWo.mem_nhds hwW), nhdsWithin_le_nhds
    (hgc.continuousAt.preimage_mem_nhds (hWo'.mem_nhds (by rw [← h1.self_of_nhds]; exact hwW')))] with σ h2 h3 h4
  obtain ⟨h5, h6⟩ := hG σ ⟨h3, subset_closure h2⟩
  obtain ⟨h7, h8⟩ := hG' _ ⟨h4, subset_closure ((HS.smul_mem_piece_iff _).2 h2)⟩
  refine e.injOn h5 h7 ?_
  rw [h6, h8]
  show G • σ = G' • ((G'⁻¹ * G) • σ)
  rw [mul_smul, smul_inv_smul]

/-- **The development of a circle from the hyperbolic side is unique up to `G̃`**, light-like points
allowed: two hyperbolic-side pairs `(E, D)`, `(E, D₂)` with the same `E` have `D₂ = γ ∘ D`, one `γ ∈ G̃`. -/
theorem exists_eq_comp (hA : IsSingularHSSurface M A) (h : IsHypSidePair A Z H b E D)
    (h' : IsHypSidePair A Z H b E D₂) : ∃ γ : GTilde, ∀ s, D₂ s = γ (D s) := by
  haveI := hA.1.t2Space
  have hbc : Continuous fun s => bdPt b (D s) := (continuous_bdPt b).comp h.contD
  have hbc₂ : Continuous fun s => bdPt b (D₂ s) := (continuous_bdPt b).comp h'.contD
  suffices hloc : ∀ a, ∃ γ : GTilde, ∀ᶠ s in 𝓝 a, D₂ s = γ (D s) by
    obtain ⟨γ, hγ⟩ := exists_forall_germ (D₁ := D₂) h.isOpenMap isPreconnected_univ (fun a _ => hloc a) (mem_univ 0)
    exact ⟨γ, fun s => (hγ s trivial).self_of_nhds⟩
  intro a
  obtain ⟨N, k, hk⟩ := h.side a
  obtain ⟨N', k', hk'⟩ := h'.side a
  -- beside `a` the photons are regular, on one side by one `γ`
  obtain ⟨u, hu, hau⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (((h.eventually_regular hA a).filter_mono
    (nhdsWithin_mono a fun x (hx : a < x) => hx.ne')).and (nhdsWithin_le_nhds ((hk.eventually h.contD).and
      (hk'.eventually h'.contD))))
  have hau' : a < u := hu
  have hreg : ∀ s ∈ Ioo a u, ∃ g : Causal.Flat.lorentz 2, (∀ᶠ t in 𝓝 s, bdPt b (D₂ t) = g • bdPt b (D t)) ∧
      k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)] fun σ => k' (g • σ) := fun s hs =>
    exists_smul_of_regular h.contD h'.contD (hau hs).2.1 (hau hs).2.2 (hau hs).1.1
  obtain ⟨γ, hγ⟩ := exists_forall_germ (D₁ := D₂) h.isOpenMap (isPreconnected_Ioo (a := a) (b := u)) (fun s hs => by
    obtain ⟨g, hg, -⟩ := hreg s hs
    obtain ⟨γ, -, hγ⟩ := exists_germ_lift h'.contD h.contD hg
    exact ⟨γ, hγ⟩) (w₀ := (a + u) / 2) ⟨by linarith, by linarith⟩
  have hkk : ∀ s ∈ Ioo a u, k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)] fun σ => k' (lor γ • σ) := fun s hs => by
    obtain ⟨g, hg, hgk⟩ := hreg s hs
    obtain rfl : g = lor γ := lorentz_eq_of_arc (b := b) (a := s) h.isOpenMap (by
      filter_upwards [hg, hγ s hs] with t h1 h2
      rw [← h1, h2, bdPt_apply])
    exact hgk
  have hIoo : Ioo a u ∈ 𝓝[>] a := Ioo_mem_nhdsGT hau'
  have hval : lor γ • bdPt b (D a) = bdPt b (D₂ a) := by
    refine tendsto_nhds_unique (((continuous_const_smul (lor γ)).comp hbc).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi a))) ((hbc₂.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hIoo] with s hs
    rw [(hγ s hs).self_of_nhds, bdPt_apply]; rfl
  have hgc : Continuous fun σ : HS 2 => lor γ • σ := continuous_const_smul _
  -- so the two side maps agree at `a`, on both sides
  have hset : (fun σ : HS 2 => lor γ • σ) ⁻¹' (N' ∩ HS.piece 2 (hypPiece b)) =
      (fun σ : HS 2 => lor γ • σ) ⁻¹' N' ∩ HS.piece 2 (hypPiece b) := by
    ext σ; exact and_congr_right fun _ => HS.smul_mem_piece_iff _
  have hNa : (fun σ : HS 2 => lor γ • σ) ⁻¹' N' ∈ 𝓝 (bdPt b (D a)) :=
    hgc.continuousAt.preimage_mem_nhds (hk'.isOpen.mem_nhds (by rw [hval]; exact hk'.mem))
  have hgerm : k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D a)] fun σ => k' (lor γ • σ) := by
    refine germ_of_frequently (hk.isOpen.mem_nhds hk.mem) hNa hk.hs
      (by rw [← hset]; exact isHSMap_comp_smul hk'.hs (hk'.isOpen.inter (isOpen_hyp b)) _) ?_
    refine (hbc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))).frequently (Eventually.frequently ?_)
    filter_upwards [hIoo] with s hs using ⟨bdPt_mem_closure b _, hkk s hs⟩
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hgerm
  obtain ⟨V', hV'V, hV'o, hwV'⟩ := mem_nhds_iff.1 (inter_mem hV (inter_mem (hk.isOpen.mem_nhds hk.mem) hNa))
  have hEq : EqOn k (fun σ => k' (lor γ • σ)) (V' ∩ closure (HS.piece 2 (hypPiece b))) := by
    refine EqOn.of_subset_closure (s := V' ∩ HS.piece 2 (hypPiece b)) (fun σ hσ => hVV ⟨(hV'V hσ.1).1, hσ.2⟩)
      (hk.cont.mono (inter_subset_inter_left _ fun σ hσ => (hV'V hσ).2.1))
      (hk'.cont.comp hgc.continuousOn fun σ hσ => ⟨(hV'V hσ.1).2.2, (smul_mem_closure_iff _).2 hσ.2⟩)
      (inter_subset_inter_right _ subset_closure) hV'o.inter_closure
  obtain ⟨γ', -, hγ'⟩ := exists_germ_lift (b := b) (a := a) h'.contD h.contD (g := lor γ) (by
    filter_upwards [hbc.continuousAt.preimage_mem_nhds (hV'o.mem_nhds hwV'), hk.eq, hk'.eq,
      hbc₂.continuousAt.preimage_mem_nhds (hk'.isOpen.mem_nhds hk'.mem)] with s h1 h2 h3 h4
    refine hk'.inj ⟨h4, bdPt_mem_closure b _⟩ ⟨(hV'V h1).2.2, (smul_mem_closure_iff _).2 (bdPt_mem_closure b _)⟩ ?_
    exact h3.trans (h2.symm.trans (hEq ⟨h1, bdPt_mem_closure b _⟩)))
  exact ⟨γ', hγ'⟩

/-- **`D` is strictly increasing or strictly decreasing.** -/
theorem strictMono_or_strictAnti (h : IsHypSidePair A Z H b E D) : StrictMono D ∨ StrictAnti D :=
  h.contD.strictMono_of_inj (injective_of_isOpenMap_real h.contD h.isOpenMap)

/-- **The lifted holonomy of a hyperbolic-side pair**, light-like points allowed: `D (s + 1) = f (D s)`
for one `f ∈ G̃`, and only one. -/
theorem existsUnique_holonomy (hA : IsSingularHSSurface M A) (h : IsHypSidePair A Z H b E D) :
    ∃! f : GTilde, ∀ s, D (s + 1) = f (D s) := by
  obtain ⟨f, hf⟩ := exists_eq_comp hA h (isHypSidePair_shift h)
  refine ⟨f, hf, fun f' hf' => GTilde.eq_of_eqOn (h.isOpenMap univ isOpen_univ) ⟨_, mem_image_of_mem D (mem_univ 0)⟩ ?_⟩
  rintro _ ⟨s, -, rfl⟩
  rw [← hf s, ← hf' s]

end Pairs

/-! ## 3. Onto -/

section Onto

variable {D : ℝ → ℝ} {f : GTilde}

theorem lt_apply_of_surjective (hD : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s)) (hs : Function.Surjective D) (y : ℝ) :
    y < f y := by
  obtain ⟨s, rfl⟩ := hs y
  rw [← hf]; exact hD (by linarith)

/-- A continuous `D` with `D (s + 1) = f (D s)` and `y < f y` for all `y` is onto. -/
theorem surjective_of_lt (hc : Continuous D) (hf : ∀ s, D (s + 1) = f (D s)) (h : ∀ y, y < f y) :
    Function.Surjective D := by
  obtain ⟨c, hc0, hcf⟩ := GTilde.exists_add_le_of_forall_lt h
  have h1 : ∀ (n : ℕ) (s : ℝ), D s + n * c ≤ D (s + n) := fun n => by
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      have := hcf (D (s + n))
      rw [← hf] at this
      push_cast
      rw [← add_assoc]
      linarith [ih s]
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt (|y - D 0| / c)
  rw [div_lt_iff₀ hc0] at hn
  have h2 := abs_lt.1 hn
  have h3 := h1 n 0
  have h4 := h1 n (-n)
  rw [neg_add_cancel] at h4
  have := intermediate_value_Icc (show -(n : ℝ) ≤ 0 + n by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    hc.continuousOn
  obtain ⟨s, -, hs⟩ := this (show y ∈ _ from ⟨by linarith, by linarith⟩)
  exact ⟨s, hs⟩

/-- **`D` onto ⇔ `f y > y` for all `y`**, for `D` increasing. -/
theorem surjective_iff_lt (hc : Continuous D) (hD : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s)) :
    Function.Surjective D ↔ ∀ y, y < f y :=
  ⟨lt_apply_of_surjective hD hf, surjective_of_lt hc hf⟩

theorem apply_neg_add_one (hf : ∀ s, D (s + 1) = f (D s)) (s : ℝ) : D (-(s + 1)) = f⁻¹ (D (-s)) := by
  have := hf (-(s + 1))
  rw [show -(s + 1) + 1 = -s by ring] at this
  rw [this, GTilde.inv_apply_apply]

theorem surjective_reverse_iff : (Function.Surjective fun s => D (-s)) ↔ Function.Surjective D :=
  ⟨fun h y => let ⟨s, hs⟩ := h y; ⟨-s, hs⟩, fun h y => let ⟨s, hs⟩ := h y; ⟨-s, by simpa using hs⟩⟩

/-- **`D` onto ⇔ `f` has no fixed point**, `D` increasing or decreasing. -/
theorem surjective_iff_ne (hc : Continuous D) (hD : StrictMono D ∨ StrictAnti D) (hf : ∀ s, D (s + 1) = f (D s)) :
    Function.Surjective D ↔ ∀ y, f y ≠ y := by
  have key : ∀ {D : ℝ → ℝ} {f : GTilde}, Continuous D → StrictMono D → (∀ s, D (s + 1) = f (D s)) →
      (Function.Surjective D ↔ ∀ y, f y ≠ y) := fun {D f} hc hD hf => by
    rw [surjective_iff_lt hc hD hf]
    exact ⟨fun h y => (h y).ne', fun h y => GTilde.lt_apply_of_forall_ne h (x₀ := D 0) (by
      rw [← hf]; exact hD (by linarith)) y⟩
  rcases hD with hD | hD
  · exact key hc hD hf
  · rw [← surjective_reverse_iff, key (D := fun s => D (-s)) (hc.comp continuous_neg) (fun s t h => hD (neg_lt_neg h)) (apply_neg_add_one hf)]
    refine forall_congr' fun y => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · conv_lhs => rw [← h]
      exact GTilde.apply_inv_apply f y
    · conv_lhs => rw [← h]
      exact GTilde.inv_apply_apply f y

end Onto

/-! ## 4. The angle at `X`, read on `ℝP̃¹` -/

section Angle

variable {X : HS 2}

local notation "𝕄" => Causal.Minkowski 2

/-- **The angles at `X ∈ ℍ²_b` are, up to one element of `G̃`, the parameter of `ℝP̃¹`**: the point of
`∂ℍ²_b` in the direction of angle `φ` is over `γ (φ/2π)`. So increasing angles are increasing in `ℝP̃¹`, for both signs `b`
and every frame. -/
theorem exists_angle (F : TFrame X) {b : Bool} (hX : X ∈ HS.piece 2 (hypPiece b)) :
    ∃ γ : GTilde, ∀ φ : ℝ, bdPt b (γ (φ / (2 * Real.pi))) = pol F (Real.pi / 4, φ) := by
  have hπ := Real.pi_pos
  obtain ⟨γ₀, hγ₀⟩ := lor_surjective F.A
  have hA : ∀ σ : HS 2, F.A • σ = rayNormalize (HS.pole 2) (((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (σ : 𝕄)) :=
    fun σ => by
      conv_lhs => rw [← rayNormalize_raySphere (HS.pole 2) σ]
      exact smul_rayNormalize _ (raySphere_ne_zero σ) _
  have hs2 : (√2 : ℝ) * (√2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2' : ((√2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul, hs2, Complex.ofReal_one]
  cases b
  · refine ⟨γ₀ * GTilde.rot Real.pi, fun φ => ?_⟩
    rw [GTilde.coe_mul_apply, bdPt_apply, hγ₀, hA]
    have hv : ((bdPt false (GTilde.rot Real.pi (φ / (2 * Real.pi))) : HS 2) : 𝕄) =
        mink3 (-1) (Real.cos φ) (Real.sin φ) := by
      show ((-(rp1ToBdPlus _ : HS 2) : HS 2) : 𝕄) = _
      rw [coe_neg_sphere, coe_rp1ToBdPlus, GTilde.rot_apply, RP1.proj, Circle.coe_exp,
        show 2 * Real.pi * (φ / (2 * Real.pi) + Real.pi / (2 * Real.pi)) = φ + Real.pi by field_simp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_add_pi, Real.sin_add_pi]
      apply mink3_ext <;> simp
    rw [hv]
    refine ConeRecut.eq_pol_of F (r := √2) (by positivity) ?_ ?_
    · rw [ConeRecut.sg_eq F hX, TFrame.ta, ConeRecut.co_A, Real.cos_pi_div_four, hs2]; simp
    · rw [TFrame.cz, ConeRecut.co_A, Real.sin_pi_div_four, ← mul_assoc, hs2', one_mul, Circle.coe_exp]
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · refine ⟨γ₀, fun φ => ?_⟩
    rw [bdPt_apply, hγ₀, hA]
    have hv : ((bdPt true (φ / (2 * Real.pi)) : HS 2) : 𝕄) = mink3 1 (Real.cos φ) (Real.sin φ) := by
      show ((rp1ToBdPlus _ : HS 2) : 𝕄) = _
      rw [coe_rp1ToBdPlus, RP1.proj, Circle.coe_exp, show 2 * Real.pi * (φ / (2 * Real.pi)) = φ by field_simp,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hv]
    refine ConeRecut.eq_pol_of F (r := √2) (by positivity) ?_ ?_
    · rw [ConeRecut.sg_eq F hX, TFrame.ta, ConeRecut.co_A, Real.cos_pi_div_four, hs2]; simp
    · rw [TFrame.cz, ConeRecut.co_A, Real.sin_pi_div_four, ← mul_assoc, hs2', one_mul, Circle.coe_exp]
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end Angle

/-! ## 5. The arc of the sector on `Z` -/

section Arc

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b₀ : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {X : HS 2} {F : TFrame X} {j : HS 2 → M} {S : Set (HS 2)}

/-- A path on `range E` lifts through `E`. -/
theorem exists_param [T2Space M] (h : IsHypSidePair A Z H b₀ E D) {c : ℝ → M} (hc : Continuous c)
    (hcZ : ∀ t, c t ∈ Z) : ∃ s : ℝ → ℝ, Continuous s ∧ ∀ t, E (s t) = c t := by
  have hper : Function.Periodic E 1 := fun s => by
    have := apply_add_int h s 1; rwa [Int.cast_one] at this
  set ψ : AddCircle (1 : ℝ) → M := hper.lift with hψ
  have hψE : ∀ s : ℝ, ψ (s : AddCircle (1 : ℝ)) = E s := fun s => hper.lift_coe s
  have hψc : Continuous ψ := continuous_coinduced_dom.2 (by
    show Continuous fun s : ℝ => ψ (s : AddCircle (1 : ℝ)); simp only [hψE]; exact h.contE)
  have hψi : Function.Injective ψ := fun x y => by
    induction x using QuotientAddGroup.induction_on with | _ s =>
    induction y using QuotientAddGroup.induction_on with | _ t =>
    intro hst
    have h1 : E s = E t := by rw [← hψE, ← hψE]; exact hst
    obtain ⟨n, hn⟩ := (h.fiber s t).1 h1
    show ((s : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ))
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by rw [zsmul_eq_mul, mul_one, hn]⟩
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hemb := (hψc.isClosedEmbedding hψi).isEmbedding
  have hu : ∀ t, ∃ u, ψ u = c t := fun t => by
    have := hcZ t
    rw [← h.range] at this
    obtain ⟨s, hs⟩ := this
    exact ⟨s, by rw [hψE, hs]⟩
  choose u hu using hu
  have huc : Continuous u := hemb.isInducing.continuous_iff.2 (by
    rw [show ψ ∘ u = c from funext hu]; exact hc)
  obtain ⟨s, hs⟩ := RP1.exists_lift ⟨fun t => RP1.addCircleHomeomorph (u t), RP1.addCircleHomeomorph.continuous.comp huc⟩
  refine ⟨s, s.continuous, fun t => ?_⟩
  have h1 : RP1.addCircleHomeomorph ((s t : ℝ) : AddCircle (1 : ℝ)) = RP1.addCircleHomeomorph (u t) := by
    rw [RP1.addCircleHomeomorph_coe]; exact hs t
  rw [← hψE, RP1.addCircleHomeomorph.injective h1, hu]

/-- An HS-map defined about a point of `∂ℍ²_b` where it takes the value `E v` agrees, up to one element of `SO₀(1,2)`,
with every side map at `v`, on the closed disc. -/
theorem exists_match {v : ℝ} {N : Set (HS 2)} {k : HS 2 → M} (hk : IsSideMap A H b₀ E D v N k)
    (hj : IsHSMap A S j) (hS : IsOpen S) {p : HS 2} (hp : p ∈ S) (hpv : j p = E v) :
    ∃ g : Causal.Flat.lorentz 2, g • bdPt b₀ (D v) = p ∧
      ∀ᶠ σ in 𝓝 (bdPt b₀ (D v)), σ ∈ closure (HS.piece 2 (hypPiece b₀)) → k σ = j (g • σ) := by
  have hs : E v ∉ A.sing := hpv ▸ (hj.2 p hp).1
  obtain ⟨e, he, hve⟩ := A.exists_chart hs
  have hpe : j p ∈ e.source := by rw [hpv]; exact hve
  obtain ⟨W, hWo, hwW, -, -, G, hG⟩ := hk.exists_chart_eq he hve univ_mem
  obtain ⟨G', hG'⟩ := hj.reading hS hp he hpe
  have h1 : (G'⁻¹ * G) • bdPt b₀ (D v) = p := by
    rw [mul_smul, inv_smul_eq_iff, ← (hG _ ⟨hwW, bdPt_mem_closure b₀ _⟩).2, hk.apply, ← hpv]
    exact hG'.self_of_nhds
  refine ⟨G'⁻¹ * G, h1, ?_⟩
  have hgc : Tendsto (fun σ : HS 2 => (G'⁻¹ * G) • σ) (𝓝 (bdPt b₀ (D v))) (𝓝 p) := by
    have := (continuous_const_smul (G'⁻¹ * G) : Continuous fun σ : HS 2 => (G'⁻¹ * G) • σ).tendsto (bdPt b₀ (D v))
    rwa [h1] at this
  filter_upwards [hWo.mem_nhds hwW, hgc.eventually hG',
    hgc.eventually ((hj.continuousAt hS hp).preimage_mem_nhds (e.open_source.mem_nhds hpe))] with σ h2 h3 h4 h5
  obtain ⟨h6, h7⟩ := hG σ ⟨h2, h5⟩
  refine e.injOn h6 h4 ?_
  rw [h7, h3, mul_smul, smul_inv_smul]

/-- The height `π/4` in an open sector. -/
theorem pol_mem_sector {I : Set ℝ} {t φ : ℝ} (ht : Real.pi / 4 < t) (hφ : φ ∈ I) :
    pol F (Real.pi / 4, φ) ∈ sector F I t :=
  ⟨(Real.pi / 4, φ), ⟨⟨by positivity, ht⟩, hφ⟩, rfl⟩

theorem isOpenMap_div : IsOpenMap fun φ : ℝ => φ / (2 * Real.pi) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ (2 * Real.pi)⁻¹ (by positivity)).isOpenMap

/-- **The pair read in the sector.** `j` an injective HS-map on the sector of the directions of `]a', b'[`, `t₂ > π/4`, that sends
`∂ℍ²_b` into `Z`. On `[a₁, b₁] ⊂ ]a', b'[` there is a continuous parameter `s φ` of the point `j (π/4, φ)`, and `D (s φ) = q (φ/2π)`
for one `q ∈ G̃`. -/
theorem exists_arc [T2Space M] (h : IsHypSidePair A Z H b₀ E D) (hX : X ∈ HS.piece 2 (hypPiece b₀))
    {a' b' t₂ : ℝ} (h4 : Real.pi / 4 < t₂) (h2 : t₂ ≤ Real.pi) (hj : IsHSMap A (sector F (Ioo a' b') t₂) j)
    (hinj : InjOn j (sector F (Ioo a' b') t₂)) (hjZ : ∀ φ ∈ Ioo a' b', j (pol F (Real.pi / 4, φ)) ∈ Z)
    {a₁ b₁ : ℝ} (ha : a' < a₁) (hab : a₁ < b₁) (hb : b₁ < b') :
    ∃ (s : ℝ → ℝ) (q : GTilde), Continuous s ∧
      ∀ φ ∈ Icc a₁ b₁, E (s φ) = j (pol F (Real.pi / 4, φ)) ∧ D (s φ) = q (φ / (2 * Real.pi)) := by
  have hSo : IsOpen (sector F (Ioo a' b') t₂) := ConeRecut.isOpen_sector F isOpen_Ioo h2
  have hI : Icc a₁ b₁ ⊆ Ioo a' b' := Icc_subset_Ioo ha hb
  have hpc : Continuous fun φ : ℝ => pol F (Real.pi / 4, φ) :=
    (ConeRecut.continuous_pol F).comp (continuous_const.prodMk continuous_id)
  have hcc : Continuous fun φ : ℝ => j (pol F (Real.pi / 4, (projIcc a₁ b₁ hab.le φ : ℝ))) :=
    hj.1.comp_continuous (hpc.comp (continuous_subtype_val.comp continuous_projIcc))
      fun φ => pol_mem_sector h4 (hI (projIcc a₁ b₁ hab.le φ).2)
  obtain ⟨s, hsc, hs⟩ := exists_param h hcc fun φ => hjZ _ (hI (projIcc a₁ b₁ hab.le φ).2)
  have hs' : ∀ φ ∈ Icc a₁ b₁, E (s φ) = j (pol F (Real.pi / 4, φ)) := fun φ hφ => by
    rw [hs, projIcc_of_mem _ hφ]
  obtain ⟨g₀, hg₀⟩ := exists_angle F hX
  have hloc : ∀ φ ∈ Ioo a₁ b₁, ∃ γ : GTilde, ∀ᶠ t in 𝓝 φ, D (s t) = γ (t / (2 * Real.pi)) := fun φ hφ => by
    have hφ' := Ioo_subset_Icc_self hφ
    obtain ⟨N, k, hk⟩ := h.side (s φ)
    obtain ⟨g, hg, hgk⟩ := exists_match hk hj hSo (pol_mem_sector h4 (hI hφ')) (hs' φ hφ').symm
    have hbc : Continuous fun t => bdPt b₀ (D (s t)) := (continuous_bdPt b₀).comp (h.contD.comp hsc)
    have hgb : Tendsto (fun t => g • bdPt b₀ (D (s t))) (𝓝 φ) (𝓝 (pol F (Real.pi / 4, φ))) := by
      have := ((continuous_const_smul g : Continuous fun σ : HS 2 => g • σ).comp hbc).tendsto φ
      simp only [Function.comp_apply, hg] at this; exact this
    obtain ⟨γ, -, hγ⟩ := exists_germ_lift (b := b₀) (a := φ) (D₁ := fun t => D (s t)) (D₂ := fun t => t / (2 * Real.pi))
      (h.contD.comp hsc) (by fun_prop) (g := g⁻¹ * lor g₀) (by
        filter_upwards [hbc.continuousAt.eventually hgk, hsc.continuousAt.eventually hk.eq, isOpen_Ioo.mem_nhds hφ,
          hgb.eventually (hSo.mem_nhds (pol_mem_sector h4 (hI hφ')))] with t h1 h2 h3 h4'
        have h3' := Ioo_subset_Icc_self h3
        rw [mul_smul, ← bdPt_apply, hg₀, eq_inv_smul_iff]
        refine hinj h4' (pol_mem_sector h4 (hI h3')) ?_
        rw [← h1 (bdPt_mem_closure b₀ _), ← hs' t h3']; exact h2)
    exact ⟨γ, hγ⟩
  obtain ⟨q, hq⟩ := exists_forall_germ (D₁ := fun t => D (s t)) isOpenMap_div (isPreconnected_Ioo (a := a₁) (b := b₁)) hloc
    (w₀ := (a₁ + b₁) / 2) ⟨by linarith, by linarith⟩
  refine ⟨s, q, hsc, fun φ hφ => ⟨hs' φ hφ, ?_⟩⟩
  have hEq : EqOn (fun t => D (s t)) (fun t => q (t / (2 * Real.pi))) (Ioo a₁ b₁) := fun t ht => (hq t ht).self_of_nhds
  have := hEq.closure (h.contD.comp hsc) ((GTilde.continuous q).comp (by fun_prop))
  rw [closure_Ioo hab.ne] at this
  exact this hφ

/-- `j` maps the part of the sector in `ℍ²_b` into `H`. -/
theorem mapsTo_sector (hH : H ∈ A.hypRegions b₀) (h : IsHypSidePair A Z H b₀ E D)
    (hX : X ∈ HS.piece 2 (hypPiece b₀)) {a' b' t₁ : ℝ} (h4 : Real.pi / 4 < t₁) (h34 : t₁ < 3 * Real.pi / 4)
    (hj : IsHSMap A (sector F (Ioo a' b') t₁) j) {φ : ℝ} (hφ : φ ∈ Ioo a' b') {v : ℝ}
    (hv : j (pol F (Real.pi / 4, φ)) = E v) : MapsTo j (sector F (Ioo a' b') (Real.pi / 4)) H := by
  have hπ := Real.pi_pos
  have hSo : IsOpen (sector F (Ioo a' b') t₁) := ConeRecut.isOpen_sector F isOpen_Ioo (by linarith)
  have hsub : sector F (Ioo a' b') (Real.pi / 4) ⊆ sector F (Ioo a' b') t₁ :=
    image_mono (prod_mono (Ioo_subset_Ioo_right h4.le) le_rfl)
  obtain ⟨N, k, hk⟩ := h.side v
  obtain ⟨g, hg, hgk⟩ := exists_match hk hj hSo (pol_mem_sector h4 hφ) hv
  have hgc : Tendsto (fun σ : HS 2 => g • σ) (𝓝 (bdPt b₀ (D v))) (𝓝 (pol F (Real.pi / 4, φ))) := by
    have := (continuous_const_smul g : Continuous fun σ : HS 2 => g • σ).tendsto (bdPt b₀ (D v))
    rwa [hg] at this
  obtain ⟨σ, ⟨⟨h1, h2⟩, h3⟩, hσ⟩ := mem_closure_iff_nhds.1 (bdPt_mem_closure b₀ (D v)) _
    (inter_mem (inter_mem hgk (hgc.eventually (hSo.mem_nhds (pol_mem_sector h4 hφ)))) (hk.isOpen.mem_nhds hk.mem))
  have hσH : j (g • σ) ∈ H := by
    rw [← mem_setOf.1 h1 (subset_closure hσ)]; exact hk.maps ⟨h3, hσ⟩
  obtain ⟨⟨t, ψ⟩, htψ, hσt⟩ := (h2 : g • σ ∈ sector F (Ioo a' b') t₁)
  have ht : t < Real.pi / 4 := (ConeRecut.pol_mem_hypPiece_iff F hX htψ.1.1.le (htψ.1.2.trans h34) ψ).1 (by
    rw [hσt]; exact (HS.smul_mem_piece_iff g).2 hσ)
  rw [← hσt] at hσH
  obtain ⟨y, hy, rfl⟩ := hH
  rw [connectedComponentIn_eq hσH]
  refine mapsTo_iff_image_subset.2 (IsPreconnected.subset_connectedComponentIn (((isPreconnected_Ioo.prod
    isPreconnected_Ioo).image _ (ConeRecut.continuous_pol F).continuousOn).image j (hj.1.mono hsub))
    (mem_image_of_mem j ⟨(t, ψ), ⟨⟨htψ.1.1, ht⟩, htψ.2⟩, rfl⟩) ?_)
  rintro _ ⟨τ, hτ, rfl⟩
  obtain ⟨e, he, hτe⟩ := A.exists_chart (hj.2 τ (hsub hτ)).1
  obtain ⟨G, hG⟩ := hj.reading hSo (hsub hτ) he hτe
  refine Or.inl ⟨e, he, hτe, ?_⟩
  rw [hG.self_of_nhds, HS.smul_mem_piece_iff]
  obtain ⟨⟨t', ψ'⟩, h5, rfl⟩ := hτ
  exact (ConeRecut.pol_mem_hypPiece_iff F hX h5.1.1.le (by linarith [h5.1.2]) ψ').2 h5.1.2

end Arc

/-! ## 6. Side maps for `A′` -/

section Recut

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b₀ : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {X : HS 2} {F : TFrame X} {j : HS 2 → M} {x : M} {θ a' a b b' t₁ t₂ : ℝ}
  {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {h : ℝ ≃ₜ ℝ}

/-- **Off the closed sector the side maps of `A` are side maps of `A′`.** -/
theorem exists_sideMap_outside (hR : IsConeRecut A x F θ a' a b b' t₁ j U A' h) {E' : ℝ → U} (hE'c : Continuous E')
    (hE' : ∀ s, (E' s : M) = E s) {v : ℝ} (hv : E v ∉ insert x (j '' sector F (Icc a b) t₁))
    {N : Set (HS 2)} {k : HS 2 → M} (hk : IsSideMap A H b₀ E D v N k) :
    ∃ N' k', IsSideMap A' (Subtype.val ⁻¹' H) b₀ E' D v N' k' := by
  obtain ⟨ψ, hs, he, hi⟩ := hR.outside
  have hvs : E' v ∈ ψ.source := by rw [hs]; show (E' v : M) ∉ _; rw [hE']; exact hv
  have hψE : ∀ s, ψ (E' s) = E s := fun s => by rw [he, hE']
  have hvt : E v ∈ ψ.target := by rw [← hψE]; exact ψ.map_source hvs
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hk.tendsto (ψ.open_target.mem_nhds hvt))
  obtain ⟨V', hV'V, hV'o, hwV'⟩ := mem_nhds_iff.1 hV
  have hk' := hk.mono (hk.isOpen.inter hV'o) ⟨hk.mem, hwV'⟩ inter_subset_left
  have htgt : ∀ σ ∈ (N ∩ V') ∩ closure (HS.piece 2 (hypPiece b₀)), k σ ∈ ψ.target := fun σ hσ =>
    hVV ⟨hV'V hσ.1.2, hσ.2⟩
  have hsub : (N ∩ V') ∩ HS.piece 2 (hypPiece b₀) ⊆ (N ∩ V') ∩ closure (HS.piece 2 (hypPiece b₀)) :=
    inter_subset_inter_right _ subset_closure
  have hcont : ContinuousOn (fun σ => ψ.symm (k σ)) ((N ∩ V') ∩ closure (HS.piece 2 (hypPiece b₀))) :=
    ψ.continuousOn_symm.comp hk'.cont htgt
  refine ⟨N ∩ V', fun σ => ψ.symm (k σ), hk'.isOpen, hk'.mem, hcont,
    fun σ hσ τ hτ hst => hk'.inj hσ hτ (ψ.symm.injOn (htgt σ hσ) (htgt τ hτ) hst), ⟨hcont.mono hsub, fun σ hσ => ?_⟩,
    fun σ hσ => ?_, ?_⟩
  · have hσt := htgt σ (hsub hσ)
    have hσs := ψ.map_target hσt
    have hreg : ψ.symm (k σ) ∉ A'.sing := fun hc => (hk'.hs.2 σ hσ).1 (by
      have := (hi.1 _ hσs).2 hc; rwa [ψ.right_inv hσt] at this)
    refine ⟨hreg, fun e₁ he₁ hσe₁ => ?_⟩
    obtain ⟨e₀, he₀, hσe₀⟩ := A.exists_chart (hk'.hs.2 σ hσ).1
    obtain ⟨G, hG⟩ := (hk'.hs.2 σ hσ).2 e₀ he₀ hσe₀
    obtain ⟨g, hg⟩ := hi.2 _ hσs hreg e₁ he₁ hσe₁ e₀ he₀ (by rw [ψ.right_inv hσt]; exact hσe₀)
    have ht : Tendsto (fun σ => ψ.symm (k σ)) (𝓝[(N ∩ V') ∩ HS.piece 2 (hypPiece b₀)] σ) (𝓝 (ψ.symm (k σ))) :=
      (hcont.mono hsub) σ hσ
    refine ⟨g⁻¹ * G, ?_⟩
    filter_upwards [hG, ht.eventually hg, self_mem_nhdsWithin] with τ h1 h2 h3
    rw [ψ.right_inv (htgt τ (hsub h3)), h1] at h2
    rw [mul_smul, h2, inv_smul_smul]
  · show ((ψ.symm (k σ) : U) : M) ∈ H
    rw [← he, ψ.right_inv (htgt σ (hsub hσ))]; exact hk'.maps hσ
  · filter_upwards [hk'.eq, hE'c.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hvs)] with s h1 h2
    show ψ.symm (k _) = E' s
    rw [h1, ← hψE, ψ.left_inv h2]

/-- **In the sector `j ∘ Σ_h⁻¹` is a side map of `A′`**, for the development `q (h φ/2π)` of the photon `j (π/4, φ)`. -/
theorem exists_sideMap_sector (hR : IsConeRecut A x F θ a' a b b' t₁ j U A' h) (hX : X ∈ HS.piece 2 (hypPiece b₀))
    (h4 : Real.pi / 4 < t₁) (h34 : t₁ < 3 * Real.pi / 4)
    (hj : IsHSMap A (sector F (Ioo a' b') t₁) j) (hjH : MapsTo j (sector F (Ioo a' b') (Real.pi / 4)) H)
    {E' : ℝ → U} (hE' : ∀ s, (E' s : M) = E s) {D' ang : ℝ → ℝ} {q : GTilde} {v : ℝ}
    (hv : ∀ᶠ s in 𝓝 v, ang s ∈ Ioo a' b' ∧ E s = j (pol F (Real.pi / 4, ang s)) ∧ D' s = q (h (ang s) / (2 * Real.pi))) :
    ∃ N k, IsSideMap A' (Subtype.val ⁻¹' H) b₀ E' D' v N k := by
  have hπ := Real.pi_pos
  obtain ⟨K, hK, hKi, hKv⟩ := hR.exists_isHSMap fun σ hσ => (hj.2 σ hσ).1
  obtain ⟨g₀, hg₀⟩ := exists_angle F hX
  set W := sector F (Ioo a' (b' + (2 * Real.pi - θ))) t₁ with hW
  have hWo : IsOpen W := ConeRecut.isOpen_sector F isOpen_Ioo (by linarith)
  have hWm : ∀ {s}, ang s ∈ Ioo a' b' → h (ang s) ∈ Ioo a' (b' + (2 * Real.pi - θ)) := fun hs => by
    rw [← hR.h_image]; exact mem_image_of_mem _ hs
  set D₀ : ℝ → ℝ := fun s => g₀ (h (ang s) / (2 * Real.pi)) with hD₀
  have hside : IsSideMap A' (Subtype.val ⁻¹' H) b₀ E' D₀ v W K := by
    refine ⟨hWo, ?_, hK.1.mono inter_subset_left, hKi.mono inter_subset_left, hK.mono inter_subset_left, ?_, ?_⟩
    · show bdPt b₀ (D₀ v) ∈ W
      rw [hD₀, hg₀]; exact pol_mem_sector h4 (hWm hv.self_of_nhds.1)
    · rintro _ ⟨⟨⟨t, ψ⟩, ⟨ht, hψ⟩, rfl⟩, hH⟩
      have ht4 := (ConeRecut.pol_mem_hypPiece_iff F hX ht.1.le (ht.2.trans h34) ψ).1 hH
      have hψ' : ψ ∈ h '' Ioo a' b' := by rw [hR.h_image]; exact hψ
      obtain ⟨φ, hφ, rfl⟩ := hψ'
      show (K (pol F (t, h φ)) : M) ∈ H
      rw [hKv t ht φ hφ]
      exact hjH ⟨(t, φ), ⟨⟨ht.1, ht4⟩, hφ⟩, rfl⟩
    · filter_upwards [hv] with s hs
      refine Subtype.ext ?_
      show (K (bdPt b₀ (D₀ s)) : M) = _
      rw [hD₀, hg₀, hKv _ ⟨by positivity, h4⟩ _ hs.1, hE', hs.2.1]
  refine ⟨_, _, isSideMap_smul hside (q * g₀⁻¹) ?_⟩
  filter_upwards [hv] with s hs
  rw [hs.2.2, GTilde.coe_mul_apply, hD₀, GTilde.inv_apply_apply]

/-- A function with `P (v + 1) = f (P v)` near `v = ω − 1` agrees near every point of the period `[ω − 1, ω]` with one
`D′` such that `D′ (s + 1) = f (D′ s)` for all `s`. -/
theorem exists_equivariant {P : ℝ → ℝ} {f : GTilde} {ω : ℝ} (hP : ∀ᶠ v in 𝓝 (ω - 1), P (v + 1) = f (P v)) :
    ∃ D' : ℝ → ℝ, (∀ (s : ℝ) (n : ℤ), D' (s + n) = (f ^ n) (D' s)) ∧
      ∀ v ∈ Icc (ω - 1) ω, ∀ᶠ s in 𝓝 v, D' s = P s := by
  set m : ℝ → ℤ := fun s => ⌊s - ω⌋ + 1 with hm
  have hmn : ∀ (s : ℝ) (n : ℤ), m (s + n) = m s + n := fun s n => by
    simp only [hm]; rw [show s + n - ω = s - ω + n by ring, Int.floor_add_intCast]; ring
  have hm0 : ∀ s ∈ Ico (ω - 1) ω, m s = 0 := fun s hs => by
    have : ⌊s - ω⌋ = -1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hs.1, hs.2]
    simp only [hm, this]; norm_num
  have hm1 : ∀ s ∈ Ico ω (ω + 1), m s = 1 := fun s hs => by
    have : ⌊s - ω⌋ = 0 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hs.1, hs.2]
    simp only [hm, this]; norm_num
  have hm2 : ∀ s ∈ Ico (ω - 2) (ω - 1), m s = -1 := fun s hs => by
    have : ⌊s - ω⌋ = -2 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hs.1, hs.2]
    simp only [hm, this]; norm_num
  refine ⟨fun s => (f ^ m s) (P (s - m s)), fun s n => ?_, fun v hv => ?_⟩
  · simp only [hmn]
    rw [show s + n - ((m s + n : ℤ) : ℝ) = s - m s by push_cast; ring, add_comm (m s), zpow_add, GTilde.coe_mul_apply]
  · rcases hv.1.eq_or_lt with h1 | h1
    · rw [← h1]
      filter_upwards [hP, Ioo_mem_nhds (show ω - 2 < ω - 1 by linarith) (show ω - 1 < ω by linarith)] with s h2 h3
      rcases lt_or_ge s (ω - 1) with h4 | h4
      · simp only [hm2 s ⟨h3.1.le, h4⟩]
        rw [show s - ((-1 : ℤ) : ℝ) = s + 1 by push_cast; ring, h2, zpow_neg_one, GTilde.inv_apply_apply]
      · simp only [hm0 s ⟨h4, h3.2⟩]; simp
    · rcases hv.2.eq_or_lt with h2 | h2
      · rw [h2]
        have hP' : ∀ᶠ s in 𝓝 ω, P (s - 1 + 1) = f (P (s - 1)) :=
          (show ContinuousAt (fun s : ℝ => s - 1) ω by fun_prop).eventually hP
        filter_upwards [hP', Ioo_mem_nhds (show ω - 1 < ω by linarith) (show ω < ω + 1 by linarith)] with s h3 h4
        rcases lt_or_ge s ω with h5 | h5
        · simp only [hm0 s ⟨h4.1.le, h5⟩]; simp
        · simp only [hm1 s ⟨h5, h4.2⟩]
          rw [sub_add_cancel] at h3
          rw [h3, zpow_one]; simp
      · filter_upwards [Ioo_mem_nhds h1 h2] with s hs
        simp only [hm0 s ⟨hs.1.le, hs.2⟩]; simp

end Recut

/-! ## 7. The theorem -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b₀ : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {X : HS 2} {F : TFrame X} {j : HS 2 → M} {x : M} {θ a' a b b' t₁ t₂ : ℝ}
  {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {h : ℝ ≃ₜ ℝ}

/-- **The hypotheses of the title on `A`, `x`, `X`, `I ⊂ I′`, `t₁ < t₂`, `j`, `U`, `A′`, `H`, `Z`** (N65 § 2, step 3, « the circle »):
`A′` is `A` re-cut at `x ∈ H` along the sector seen by `j`, the arc `K` is at a height `t₁` between those of `∂ℍ²_b` (`π/4`) and
of `∂ℍ²_{−b}` (`3π/4`), and `j` sends the directions of `I′` on `∂ℍ²_b` into `Z`. -/
structure IsCircleRecut (A : SingularHSStructure M) (Z H : Set M) (b₀ : Bool) (x : M) (F : TFrame X) (θ a' a b b' t₁ t₂ : ℝ)
    (j : HS 2 → M) (U : TopologicalSpace.Opens M) (A' : SingularHSStructure U) (h : ℝ ≃ₜ ℝ) : Prop where
  isSurface : IsSingularHSSurface M A
  /-- `X ∈ ℍ²_b` -/
  mem_hyp : X ∈ HS.piece 2 (hypPiece b₀)
  mem_regions : H ∈ A.hypRegions b₀
  /-- `x ∈ H` -/
  mem_H : x ∈ H
  /-- the cone angle is at most `2π` -/
  θ_le : θ ≤ 2 * Real.pi
  /-- `I = [a, b]` is in the open arc `I′ = ]a', b'[`, not reduced to a point -/
  lt_a : a' < a
  lt_b : a < b
  lt_b' : b < b'
  /-- the angle of `I′` is less than `θ` -/
  arc_lt : b' - a' < θ
  lt_t₁ : Real.pi / 4 < t₁
  t₁_lt : t₁ < 3 * Real.pi / 4
  t₁_lt_t₂ : t₁ < t₂
  t₂_lt : t₂ < Real.pi
  isHSMap : IsHSMap A (sector F (Ioo a' b') t₂) j
  injOn : InjOn j (sector F (Ioo a' b') t₂)
  /-- `j(S(I′, t₂) ∩ ∂ℍ²_b) ⊆ Z` -/
  arc_subset : ∀ φ ∈ Ioo a' b', j (pol F (Real.pi / 4, φ)) ∈ Z
  recut : IsConeRecut A x F θ a' a b b' t₁ j U A' h

omit [TopologicalSpace M] in
/-- The clause of the title « `j(S(I′, t₂)) ∩ Z = j(S(I′, t₂) ∩ ∂ℍ²_b)` » gives `IsCircleRecut.arc_subset`. -/
theorem arc_subset_of_inter_eq (hX : X ∈ HS.piece 2 (hypPiece b₀)) (h4 : Real.pi / 4 < t₂)
    (hZ : j '' sector F (Ioo a' b') t₂ ∩ Z = j '' (sector F (Ioo a' b') t₂ ∩ HS.piece 2 (bdPiece b₀))) :
    ∀ φ ∈ Ioo a' b', j (pol F (Real.pi / 4, φ)) ∈ Z := fun φ hφ => by
  have h1 : j (pol F (Real.pi / 4, φ)) ∈ j '' (sector F (Ioo a' b') t₂ ∩ HS.piece 2 (bdPiece b₀)) :=
    mem_image_of_mem j ⟨pol_mem_sector h4 hφ, (ConeRecut.pol_mem_bdPiece_iff F hX (by positivity)
      (by linarith [Real.pi_pos]) φ).2 rfl⟩
  rw [← hZ] at h1
  exact h1.2

namespace IsCircleRecut

variable (S : IsCircleRecut A Z H b₀ x F θ a' a b b' t₁ t₂ j U A' h)
include S

theorem θ_pos : 0 < θ := by linarith [S.lt_a, S.lt_b, S.lt_b', S.arc_lt]

/-- The arc removed is in `dS²(Σ)`. -/
theorem compl_subset_dsPart : (U : Set M)ᶜ ⊆ A.dsPart := by
  rw [S.recut.coe_U, compl_compl]
  rintro _ ⟨_, ⟨⟨t, φ⟩, hv, rfl⟩, rfl⟩
  obtain rfl : t = t₁ := hv.1
  have h4 := S.lt_t₁
  have h34 := S.t₁_lt
  have hS : pol F (t, φ) ∈ sector F (Ioo a' b') t₂ :=
    ⟨(t, φ), ⟨⟨by linarith [Real.pi_pos], S.t₁_lt_t₂⟩, Icc_subset_Ioo S.lt_a S.lt_b' hv.2⟩, rfl⟩
  obtain ⟨e, he, hze⟩ := A.exists_chart (S.isHSMap.2 _ hS).1
  obtain ⟨g, hg⟩ := (S.isHSMap.2 _ hS).2 e he hze
  refine Or.inl ⟨e, he, hze, ?_⟩
  have h1 : e (j (pol F (t, φ))) = g • pol F (t, φ) := hg.self_of_nhdsWithin hS
  rw [h1, HS.smul_mem_piece_iff, HS.mem_piece_iff_region]
  obtain ⟨k, hk, hQ⟩ := ConeRecut.minkQ_pol F t φ
  have : Real.cos (2 * t) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  unfold HS.region
  rw [if_pos (by rw [hQ]; nlinarith)]

/-- **`closure H ⊆ U`.** -/
theorem closure_subset : closure H ⊆ U := by
  intro m hm
  by_contra hc
  have hd := S.compl_subset_dsPart hc
  by_cases hmH : m ∈ H
  · obtain ⟨y, hy, rfl⟩ := S.mem_regions
    exact disjoint_left.1 (A.disjoint_hypPart_dsPart b₀) (connectedComponentIn_subset _ _ hmH) hd
  · have hp : m ∈ A.photonPart := RegionFrontier.IsRegion.frontier_subset S.isSurface (Or.inr ⟨b₀, S.mem_regions⟩)
      ⟨hm, fun hi => hmH (interior_subset hi)⟩
    exact hp (Or.inr hd)

/-- **`H` is a region of `A′` of sign `b`.** -/
theorem mem_hypRegions : (Subtype.val ⁻¹' H : Set U) ∈ A'.hypRegions b₀ := by
  have hHU : H ⊆ U := subset_closure.trans S.closure_subset
  obtain ⟨y, hy, rfl⟩ := S.mem_regions
  have hR := S.recut
  have hyH := mem_connectedComponentIn hy
  refine ⟨⟨y, hHU hyH⟩, by rw [hR.hypPart_eq]; exact hy, ?_⟩
  apply Subset.antisymm
  · refine IsPreconnected.subset_connectedComponentIn ?_ hyH ?_
    · have h1 : IsPreconnected ((↑) '' ((↑) ⁻¹' connectedComponentIn (A.hypPart b₀) y : Set U) : Set M) := by
        rw [show ((↑) '' ((↑) ⁻¹' connectedComponentIn (A.hypPart b₀) y : Set U) : Set M) =
          connectedComponentIn (A.hypPart b₀) y from
          Set.image_preimage_eq_of_subset fun m hm => ⟨⟨m, hHU hm⟩, rfl⟩]
        exact isPreconnected_connectedComponentIn
      exact IsInducing.subtypeVal.isPreconnected_image.1 h1
    · rw [hR.hypPart_eq]; exact preimage_mono (connectedComponentIn_subset _ _)
  · rw [← image_subset_iff]
    refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn) ?_ ?_
    · exact ⟨_, mem_connectedComponentIn (by rw [hR.hypPart_eq]; exact hy), rfl⟩
    · rw [image_subset_iff, ← hR.hypPart_eq]; exact connectedComponentIn_subset _ _

omit S in
/-- A pair of `Z`, `H` has its circle in `closure H`. -/
theorem mem_closure_of_pair (hP : IsHypSidePair A Z H b₀ E D) (s : ℝ) : E s ∈ closure H := by
  obtain ⟨N, k, hk⟩ := hP.side s
  haveI : (𝓝[HS.piece 2 (hypPiece b₀)] bdPt b₀ (D s)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (bdPt_mem_closure b₀ _)
  refine mem_closure_of_tendsto (hk.tendsto.mono_left (nhdsWithin_mono _ subset_closure)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hk.isOpen.mem_nhds hk.mem)] with σ h1 h2
  exact hk.maps ⟨h2, h1⟩

/-- **The new pair, `D` increasing**: a hyperbolic-side pair `(E, D′)` for `Z`, `H`, `b` and `A′`, `D′` increasing, with
`D′ (s + 1) = ρ (f (D′ s))`, `ρ = q R̃(2π − θ) q⁻¹`, where `q ∈ G̃` is such that `D = q (φ/2π)` at the photon `j (π/4, φ)`, `φ ∈ I`, for a
continuous choice of its parameter. -/
theorem exists_pair_of_strictMono (hP : IsHypSidePair A Z H b₀ E D) (hD : StrictMono D) {f : GTilde}
    (hf : ∀ s, D (s + 1) = f (D s)) :
    ∃ (E' : ℝ → U) (D' : ℝ → ℝ) (q : GTilde), (∀ s, (E' s : M) = E s) ∧
      IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' ∧ StrictMono D' ∧
      (∀ s, D' (s + 1) = (q * GTilde.rot (2 * Real.pi - θ) * q⁻¹ * f) (D' s)) ∧
      ∃ s : ℝ → ℝ, Continuous s ∧ ∀ φ ∈ Icc a b, E (s φ) = j (pol F (Real.pi / 4, φ)) ∧
        D (s φ) = q (φ / (2 * Real.pi)) := by
  have hA := S.isSurface
  haveI := hA.1.t2Space
  have hπ := Real.pi_pos
  have hR := S.recut
  have hjt : IsHSMap A (sector F (Ioo a' b') t₁) j :=
    S.isHSMap.mono (image_mono (prod_mono (Ioo_subset_Ioo_right S.t₁_lt_t₂.le) le_rfl))
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between S.lt_a
  obtain ⟨b₁, hb₁, hb₁'⟩ := exists_between S.lt_b'
  have hab₁ : a₁ < b₁ := ha₁'.trans (S.lt_b.trans hb₁)
  have hI₁ : Icc a₁ b₁ ⊆ Ioo a' b' := Icc_subset_Ioo ha₁ hb₁'
  have h42 : Real.pi / 4 < t₂ := S.lt_t₁.trans S.t₁_lt_t₂
  obtain ⟨s, q, hsc, hsq⟩ := exists_arc hP S.mem_hyp h42 S.t₂_lt.le S.isHSMap S.injOn S.arc_subset ha₁ hab₁ hb₁'
  have hdiv : ∀ {φ φ' : ℝ}, φ < φ' → φ / (2 * Real.pi) < φ' / (2 * Real.pi) := fun h => by gcongr
  have hsm : StrictMonoOn s (Icc a₁ b₁) := fun φ hφ φ' hφ' hlt => by
    rw [← hD.lt_iff_lt, (hsq φ hφ).2, (hsq φ' hφ').2]
    exact GTilde.strictMono q (hdiv hlt)
  have ma₁ : a₁ ∈ Icc a₁ b₁ := ⟨le_rfl, hab₁.le⟩
  have mb₁ : b₁ ∈ Icc a₁ b₁ := ⟨hab₁.le, le_rfl⟩
  have ma : a ∈ Icc a₁ b₁ := ⟨ha₁'.le, (S.lt_b.trans hb₁).le⟩
  have mb : b ∈ Icc a₁ b₁ := ⟨(ha₁'.trans S.lt_b).le, hb₁.le⟩
  have hs1 : s a₁ < s a := hsm ma₁ ma ha₁'
  have hs2 : s a < s b := hsm ma mb S.lt_b
  have hs3 : s b < s b₁ := hsm mb mb₁ hb₁
  -- the sector is met once in a period
  have hpi : InjOn (pol F) (Ioo 0 t₂ ×ˢ Ioo a' b') := ConeRecut.injOn_pol F S.t₂_lt.le (fun φ h φ' h' => by
    have := S.arc_lt; have := S.θ_le
    rw [abs_lt]; constructor <;> linarith [h.1, h.2, h'.1, h'.2])
  have hs4 : s b₁ < s a₁ + 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨φ, hφ, hφs⟩ := intermediate_value_Icc hab₁.le hsc.continuousOn
      (show s a₁ + 1 ∈ Icc (s a₁) (s b₁) from ⟨by linarith, hc⟩)
    have h1 : j (pol F (Real.pi / 4, φ)) = j (pol F (Real.pi / 4, a₁)) := by
      have h2 := apply_add_int hP (s a₁) 1
      rw [Int.cast_one, ← hφs, (hsq φ hφ).1, (hsq a₁ ma₁).1] at h2
      exact h2
    have h2 := S.injOn (pol_mem_sector h42 (hI₁ hφ)) (pol_mem_sector h42 (hI₁ ma₁)) h1
    have h3 := congrArg Prod.snd (hpi ⟨⟨by positivity, h42⟩, hI₁ hφ⟩ ⟨⟨by positivity, h42⟩, hI₁ ma₁⟩ h2)
    simp only at h3
    rw [h3] at hφs
    linarith
  -- the angle of a photon of the sector
  set ang : ℝ → ℝ := fun v => q⁻¹ (D v) * (2 * Real.pi) with hang
  have hangs : ∀ φ ∈ Icc a₁ b₁, ang (s φ) = φ := fun φ hφ => by
    simp only [hang]; rw [(hsq φ hφ).2, GTilde.inv_apply_apply]; field_simp
  have hsurj : ∀ v ∈ Icc (s a₁) (s b₁), ∃ φ ∈ Icc a₁ b₁, s φ = v := fun v hv =>
    intermediate_value_Icc hab₁.le hsc.continuousOn hv
  set κ := 2 * Real.pi - θ with hκ
  set ρ := q * GTilde.rot κ * q⁻¹ with hρ
  have hρq : ∀ y, ρ (q y) = q (y + κ / (2 * Real.pi)) := fun y => by
    rw [hρ, GTilde.coe_mul_apply, GTilde.inv_apply_apply, GTilde.coe_mul_apply, GTilde.rot_apply]
  have hκ0 : 0 ≤ κ := sub_nonneg.2 S.θ_le
  have hρle : ∀ y, y ≤ ρ y := GTilde.le_conj_apply (fun y => by
    rw [GTilde.rot_apply]; have : 0 ≤ κ / (2 * Real.pi) := by positivity
    linarith) q
  -- the new development on a period
  set P : ℝ → ℝ := fun v => if v ≤ s a then D v else if v ≤ s b then q (h (ang v) / (2 * Real.pi)) else ρ (D v) with hPdef
  have hPin : ∀ v ∈ Icc (s a₁) (s b₁), P v = q (h (ang v) / (2 * Real.pi)) := fun v hv => by
    obtain ⟨φ, hφ, rfl⟩ := hsurj v hv
    have hD' := (hsq φ hφ).2
    simp only [hPdef, hangs φ hφ]
    split_ifs with h1 h2
    · rw [hR.h_before φ ⟨(hI₁ hφ).1, (hsm.le_iff_le hφ ma).1 h1⟩, hD']
    · rfl
    · rw [hR.h_after φ ⟨((hsm.lt_iff_lt mb hφ).1 (not_le.1 h2)).le, (hI₁ hφ).2⟩, hD', hρq, add_div]
  have hPl : ∀ v, v < s a → ∀ᶠ t in 𝓝 v, P t = D t := fun v hv => by
    filter_upwards [Iio_mem_nhds hv] with t ht using if_pos (le_of_lt ht)
  have hPr : ∀ v, s b < v → ∀ᶠ t in 𝓝 v, P t = ρ (D t) := fun v hv => by
    filter_upwards [Ioi_mem_nhds hv] with t ht
    have h1 : s b < t := ht
    simp only [hPdef]; rw [if_neg (not_le.2 (hs2.trans h1)), if_neg (not_le.2 h1)]
  have hPm : ∀ v ∈ Icc (s a) (s b), ∀ᶠ t in 𝓝 v, ang t ∈ Ioo a' b' ∧ E t = j (pol F (Real.pi / 4, ang t)) ∧
      P t = q (h (ang t) / (2 * Real.pi)) := fun v hv => by
    filter_upwards [Ioo_mem_nhds (hs1.trans_le hv.1) (hv.2.trans_lt hs3)] with t ht
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨?_, ?_, hPin t ht'⟩
    · obtain ⟨φ, hφ, rfl⟩ := hsurj t ht'
      rw [hangs φ hφ]; exact hI₁ hφ
    · obtain ⟨φ, hφ, rfl⟩ := hsurj t ht'
      rw [hangs φ hφ]; exact (hsq φ hφ).1
  have hangc : Continuous ang := ((GTilde.continuous q⁻¹).comp hP.contD).mul continuous_const
  have hPc : ∀ v, ContinuousAt P v := fun v => by
    rcases lt_or_ge v (s a) with h1 | h1
    · exact (hP.contD.continuousAt).congr (EventuallyEq.symm (hPl v h1))
    · rcases lt_or_ge (s b) v with h2 | h2
      · exact ((GTilde.continuous ρ).comp hP.contD).continuousAt.congr (EventuallyEq.symm (hPr v h2))
      · have hc : Continuous fun t => q (h (ang t) / (2 * Real.pi)) :=
          (GTilde.continuous q).comp ((h.continuous.comp hangc).div_const _)
        exact hc.continuousAt.congr (EventuallyEq.symm ((hPm v ⟨h1, h2⟩).mono fun t ht => ht.2.2))
  obtain ⟨D', hD'n, hD'P⟩ := exists_equivariant (P := P) (f := ρ * f) (ω := s b₁) (by
    have h1 : ∀ᶠ t in 𝓝 (s b₁ - 1), P (t + 1) = ρ (D (t + 1)) := by
      have h2 : Tendsto (fun t : ℝ => t + 1) (𝓝 (s b₁ - 1)) (𝓝 (s b₁)) := by
        have := (show Continuous fun t : ℝ => t + 1 by fun_prop).tendsto (s b₁ - 1)
        rwa [sub_add_cancel] at this
      exact h2.eventually (hPr _ hs3)
    filter_upwards [h1, hPl (s b₁ - 1) (by linarith)] with t h2 h3
    rw [h2, h3, hf]; exact (GTilde.coe_mul_apply ρ f _).symm)
  have hD'1 : ∀ t, D' (t + 1) = (ρ * f) (D' t) := fun t => by
    have := hD'n t 1; rwa [Int.cast_one, zpow_one] at this
  -- `E` in `U`
  have hEU : ∀ t, E t ∈ U := fun t => S.closure_subset (mem_closure_of_pair hP t)
  set E' : ℝ → U := fun t => ⟨E t, hEU t⟩ with hE'def
  have hE'c : Continuous E' := hP.contE.subtype_mk _
  have hE' : ∀ t, (E' t : M) = E t := fun _ => rfl
  have hred : ∀ t : ℝ, ∃ (v : ℝ) (n : ℤ), v ∈ Icc (s b₁ - 1) (s b₁) ∧ t = v + n := fun t =>
    ⟨s b₁ - 1 + Int.fract (t - s b₁), ⌊t - s b₁⌋ + 1, ⟨by linarith [Int.fract_nonneg (t - s b₁)],
      by linarith [Int.fract_lt_one (t - s b₁)]⟩, by push_cast; linarith [Int.floor_add_fract (t - s b₁)]⟩
  have hjH : MapsTo j (sector F (Ioo a' b') (Real.pi / 4)) H :=
    mapsTo_sector S.mem_regions hP S.mem_hyp S.lt_t₁ S.t₁_lt hjt (hI₁ ma) (hsq a ma).1.symm
  -- side maps on a period
  have hside₀ : ∀ v ∈ Icc (s b₁ - 1) (s b₁), ∃ N k, IsSideMap A' (Subtype.val ⁻¹' H) b₀ E' D' v N k := fun v hv => by
    have hvP := hD'P v hv
    by_cases hvm : v ∈ Icc (s a) (s b)
    · refine exists_sideMap_sector hR S.mem_hyp S.lt_t₁ S.t₁_lt hjt hjH hE' (q := q) (ang := ang) ?_
      filter_upwards [hPm v hvm, hvP] with t h1 h2
      exact ⟨h1.1, h1.2.1, h2.trans h1.2.2⟩
    · have hout : E v ∉ insert x (j '' sector F (Icc a b) t₁) := by
        rintro (h1 | ⟨_, ⟨⟨t, φ⟩, ⟨ht, hφ⟩, rfl⟩, h1⟩)
        · exact hP.notMem hA S.mem_regions v (h1 ▸ S.mem_H)
        · have hφ₁ : φ ∈ Icc a₁ b₁ := ⟨ha₁'.le.trans hφ.1, hφ.2.trans hb₁.le⟩
          have hσ : pol F (t, φ) ∈ sector F (Ioo a' b') t₁ := ⟨(t, φ), ⟨ht, hI₁ hφ₁⟩, rfl⟩
          have hreg := (hjt.2 _ hσ).1
          obtain ⟨e, he, hσe⟩ := A.exists_chart hreg
          obtain ⟨G, hG⟩ := hjt.reading (ConeRecut.isOpen_sector F isOpen_Ioo (by linarith [S.t₁_lt])) hσ he hσe
          obtain ⟨N, k, hk⟩ := hP.side v
          have h2 := hk.mem_regPiece (h1 ▸ hreg)
          rw [← h1, SingularHSStructure.mem_regPiece_iff_region he hσe, hG.self_of_nhds, HS.region_smul,
            ← HS.mem_piece_iff_region, ConeRecut.pol_mem_bdPiece_iff F S.mem_hyp ht.1.le (ht.2.trans S.t₁_lt)] at h2
          obtain rfl : t = Real.pi / 4 := h2
          rw [← (hsq φ hφ₁).1] at h1
          obtain ⟨n, hn⟩ := (hP.fiber _ _).1 h1
          have h3 : s φ ∈ Icc (s a) (s b) := ⟨(hsm.le_iff_le ma hφ₁).2 hφ.1, (hsm.le_iff_le hφ₁ mb).2 hφ.2⟩
          have hn0 : n = 0 := AnnulusFullTurn.int_eq_zero_of_abs (by
            rw [← hn, abs_lt]; constructor <;> linarith [hv.1, hv.2, h3.1, h3.2])
          rw [hn0, Int.cast_zero, sub_eq_zero] at hn
          exact hvm (hn ▸ h3)
      obtain ⟨N, k, hk⟩ := hP.side v
      obtain ⟨N', k', hk'⟩ := exists_sideMap_outside hR hE'c hE' hout hk
      rcases lt_or_ge v (s a) with h1 | h1
      · exact ⟨_, _, isSideMap_smul hk' 1 (by
          filter_upwards [hvP, hPl v h1] with t h2 h3; rw [h2, h3, GTilde.one_apply])⟩
      · have h2 : s b < v := not_le.1 fun hc => hvm ⟨h1, hc⟩
        exact ⟨_, _, isSideMap_smul hk' ρ (by filter_upwards [hvP, hPr v h2] with t h3 h4; rw [h3, h4])⟩
  have hD'c : Continuous D' := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨v, n, hv, rfl⟩ := hred t
    have h1 : ContinuousAt D' v := (hPc v).congr (EventuallyEq.symm (hD'P v hv))
    have h2 : D' = fun u => ((ρ * f) ^ n) (D' (u - n)) := funext fun u => by rw [← hD'n, sub_add_cancel]
    rw [h2]
    refine (GTilde.continuous _).continuousAt.comp ?_
    refine ContinuousAt.comp (g := D') (f := fun u : ℝ => u - n) ?_ (by fun_prop)
    rw [add_sub_cancel_right]; exact h1
  have hpair : IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' := by
    refine ⟨hE'c, ?_, fun u t => ?_, hD'c, fun t => ?_⟩
    · ext z
      rw [mem_preimage, ← hP.range]
      exact ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
    · rw [← hP.fiber]
      exact ⟨fun hu => congrArg Subtype.val hu, fun hu => Subtype.ext hu⟩
    · obtain ⟨v, n, hv, rfl⟩ := hred t
      obtain ⟨N, k, hk⟩ := hside₀ v hv
      have h1 := isSideMap_smul (D₂ := fun u => ((ρ * f) ^ n) (D' u)) hk ((ρ * f) ^ n) (Eventually.of_forall fun _ => rfl)
      refine ⟨_, _, isSideMap_reparam (φ := fun u : ℝ => u - n) (c := v + n) (by fun_prop)
        (by rw [add_sub_cancel_right]; exact h1) (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)⟩
      · refine Subtype.ext ?_
        show E u = E (u - n)
        have := apply_add_int hP (u - n) n
        rwa [sub_add_cancel] at this
      · show D' u = ((ρ * f) ^ n) (D' (u - n))
        rw [← hD'n, sub_add_cancel]
  refine ⟨E', D', q, hE', hpair, ?_, hD'1, s, hsc, fun φ hφ => hsq φ ⟨ha₁'.le.trans hφ.1, hφ.2.trans hb₁.le⟩⟩
  refine (strictMono_or_strictAnti hpair).resolve_right fun hanti => ?_
  have h1 : D' (s b₁ - 1) = D (s b₁ - 1) := by
    rw [(hD'P _ ⟨le_rfl, by linarith⟩).self_of_nhds, (hPl _ (by linarith)).self_of_nhds]
  have h2 := hanti (show s b₁ - 1 < s b₁ - 1 + 1 by linarith)
  rw [hD'1, h1, GTilde.coe_mul_apply, ← hf] at h2
  have h3 := hρle (D (s b₁ - 1 + 1))
  have h4 := hD (show s b₁ - 1 < s b₁ - 1 + 1 by linarith)
  linarith

end IsCircleRecut

/-- The bounds `y ≤ ρ y < y + 1` for a conjugate `ρ` of the lift of the rotation of angle `κ ∈ [0, 2π[`. -/
theorem rot_conj_bounds (q : GTilde) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 2 * Real.pi) (y : ℝ) :
    y ≤ (q * GTilde.rot κ * q⁻¹) y ∧ (q * GTilde.rot κ * q⁻¹) y < y + 1 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h2 : 0 ≤ κ / (2 * Real.pi) := by positivity
  have h3 : κ / (2 * Real.pi) < 1 := (div_lt_one hπ).2 h1
  have h4 : (q * GTilde.rot κ * q⁻¹) y = q (q⁻¹ y + κ / (2 * Real.pi)) := by
    rw [GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.rot_apply]
  have h5 : q (q⁻¹ y) = y := GTilde.apply_inv_apply q y
  rw [h4]
  constructor
  · conv_lhs => rw [← h5]
    exact (GTilde.strictMono q).monotone (by linarith)
  · have h6 := GTilde.map_add_int q (q⁻¹ y) 1
    rw [Int.cast_one, h5] at h6
    rw [← h6]
    exact GTilde.strictMono q (by linarith)

theorem rot_inv (c : ℝ) : (GTilde.rot c)⁻¹ = GTilde.rot (-c) :=
  inv_eq_of_mul_eq_one_right (by rw [← GTilde.rot_add, add_neg_cancel, GTilde.rot_zero])

/-- A decreasing continuous `D` with `D (s + 1) = f (D s)` is onto if `f y < y` for all `y`. -/
theorem surjective_of_gt {f : GTilde} (hc : Continuous D) (hf : ∀ s, D (s + 1) = f (D s)) (hlt : ∀ y, f y < y) :
    Function.Surjective D := by
  rw [← surjective_reverse_iff]
  refine surjective_of_lt (f := f⁻¹) (hc.comp continuous_neg) (apply_neg_add_one hf) fun y => ?_
  have h1 := hlt (f⁻¹ y)
  rwa [GTilde.apply_inv_apply] at h1

theorem apply_lt_of_surjective {f : GTilde} (hD : StrictAnti D) (hf : ∀ s, D (s + 1) = f (D s))
    (hs : Function.Surjective D) (y : ℝ) : f y < y := by
  obtain ⟨s, rfl⟩ := hs y
  rw [← hf]; exact hD (by linarith)

namespace IsCircleRecut

variable (S : IsCircleRecut A Z H b₀ x F θ a' a b b' t₁ t₂ j U A' h)
include S

/-- **The new pair, `D` decreasing.** The same with `ρ = q R̃(−(2π − θ)) q⁻¹`, so `y − 1 < ρ y ≤ y`. -/
theorem exists_pair_of_strictAnti (hP : IsHypSidePair A Z H b₀ E D) (hD : StrictAnti D) {f : GTilde}
    (hf : ∀ s, D (s + 1) = f (D s)) :
    ∃ (E' : ℝ → U) (D' : ℝ → ℝ) (q : GTilde), (∀ s, (E' s : M) = E s) ∧
      IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' ∧ StrictAnti D' ∧
      (∀ s, D' (s + 1) = (q * GTilde.rot (-(2 * Real.pi - θ)) * q⁻¹ * f) (D' s)) ∧
      ∃ s : ℝ → ℝ, Continuous s ∧ ∀ φ ∈ Icc a b, E (s φ) = j (pol F (Real.pi / 4, φ)) ∧
        D (s φ) = q (φ / (2 * Real.pi)) := by
  obtain ⟨E₁, D₁, q, h1, h2, h3, h4, s, hs, h5⟩ := S.exists_pair_of_strictMono (isHypSidePair_reverse hP)
    (fun u t h => hD (neg_lt_neg h)) (apply_neg_add_one hf)
  set ρ₁ := q * GTilde.rot (2 * Real.pi - θ) * q⁻¹ with hρ₁
  have hρ : q * GTilde.rot (-(2 * Real.pi - θ)) * q⁻¹ = ρ₁⁻¹ := by
    rw [hρ₁, ← rot_inv, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨fun u => E₁ (-u), fun u => ρ₁⁻¹ (D₁ (-u)), q, fun u => by rw [h1, neg_neg],
    isHypSidePair_smul (isHypSidePair_reverse h2) _, fun u t h => GTilde.strictMono _ (h3 (neg_lt_neg h)), fun u => ?_,
    fun φ => -s φ, hs.neg, h5⟩
  show ρ₁⁻¹ (D₁ (-(u + 1))) = _
  rw [hρ, apply_neg_add_one h4]
  have h6 : ∀ r g : GTilde, r⁻¹ * (r * g⁻¹)⁻¹ = r⁻¹ * g * r⁻¹ := fun r g => by rw [mul_inv_rev, inv_inv, mul_assoc]
  exact congrArg (fun g : GTilde => g (D₁ (-u))) (h6 ρ₁ f)

/-- **The circle after the re-cut** (T-bbs-cone-recut-circle, the precise form, `D` increasing): `closure H ⊆ U`, `H` is a
region of `A′` of sign `b`, and there is a hyperbolic-side pair `(E, D′)` for `Z`, `H`, `b` and `A′`, `D′` increasing, with
`D′ (s + 1) = ρ (f (D′ s))`, `ρ` a conjugate in `G̃` of the lift of the rotation of angle `2π − θ`, `y ≤ ρ y < y + 1`. -/
theorem circle_increasing (hP : IsHypSidePair A Z H b₀ E D) (hD : StrictMono D) {f : GTilde}
    (hf : ∀ s, D (s + 1) = f (D s)) :
    closure H ⊆ U ∧ (Subtype.val ⁻¹' H : Set U) ∈ A'.hypRegions b₀ ∧
      ∃ (E' : ℝ → U) (D' : ℝ → ℝ) (ρ : GTilde), (∀ s, (E' s : M) = E s) ∧
        IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' ∧ StrictMono D' ∧
        (∀ s, D' (s + 1) = (ρ * f) (D' s)) ∧ GTilde.IsRotLift (2 * Real.pi - θ) ρ ∧ ∀ y, y ≤ ρ y ∧ ρ y < y + 1 := by
  obtain ⟨E', D', q, h1, h2, h3, h4, -⟩ := S.exists_pair_of_strictMono hP hD hf
  exact ⟨S.closure_subset, S.mem_hypRegions, E', D', _, h1, h2, h3, h4, ⟨q, rfl⟩,
    rot_conj_bounds q (sub_nonneg.2 S.θ_le) (by linarith [S.θ_pos])⟩

/-- **`D` onto implies `D′` onto** (used in `GX.HypDegreeZero.disc_aux`), `D` increasing or decreasing, no holonomy in the statement. -/
theorem exists_surjective (hP : IsHypSidePair A Z H b₀ E D) :
    closure H ⊆ U ∧ (Subtype.val ⁻¹' H : Set U) ∈ A'.hypRegions b₀ ∧
      ∃ (E' : ℝ → U) (D' : ℝ → ℝ), (∀ s, (E' s : M) = E s) ∧
        IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' ∧
        (Function.Surjective D → Function.Surjective D') := by
  refine ⟨S.closure_subset, S.mem_hypRegions, ?_⟩
  have hκ0 : 0 ≤ 2 * Real.pi - θ := sub_nonneg.2 S.θ_le
  have hκ1 : 2 * Real.pi - θ < 2 * Real.pi := by linarith [S.θ_pos]
  obtain ⟨f, hf, -⟩ := existsUnique_holonomy S.isSurface hP
  rcases strictMono_or_strictAnti hP with hD | hD
  · obtain ⟨E', D', q, h1, h2, -, h4, -⟩ := S.exists_pair_of_strictMono hP hD hf
    refine ⟨E', D', h1, h2, fun hs => surjective_of_lt h2.contD h4 fun y => ?_⟩
    rw [GTilde.coe_mul_apply _ f]
    exact (lt_apply_of_surjective hD hf hs y).trans_le (rot_conj_bounds q hκ0 hκ1 _).1
  · obtain ⟨E', D', q, h1, h2, -, h4, -⟩ := S.exists_pair_of_strictAnti hP hD hf
    refine ⟨E', D', h1, h2, fun hs => surjective_of_gt h2.contD h4 fun y => ?_⟩
    have hρ : q * GTilde.rot (-(2 * Real.pi - θ)) * q⁻¹ = (q * GTilde.rot (2 * Real.pi - θ) * q⁻¹)⁻¹ := by
      rw [← rot_inv, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    have h5 := (rot_conj_bounds q hκ0 hκ1 ((q * GTilde.rot (-(2 * Real.pi - θ)) * q⁻¹) (f y))).1
    rw [hρ, GTilde.apply_inv_apply] at h5
    rw [GTilde.coe_mul_apply _ f, hρ]
    exact h5.trans_lt (apply_lt_of_surjective hD hf hs y)

/-- **Every pair `(E, D₂)` of `Z`, `H`, `b` for `A′`** has its holonomy conjugate in `G̃` to `ρ f`, `D` increasing. -/
theorem holonomy_conj (hP : IsHypSidePair A Z H b₀ E D) (hD : StrictMono D) {f : GTilde}
    (hf : ∀ s, D (s + 1) = f (D s)) {E₂ : ℝ → U} {D₂ : ℝ → ℝ} (hE₂ : ∀ s, (E₂ s : M) = E s)
    (hP₂ : IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E₂ D₂) {f₂ : GTilde}
    (hf₂ : ∀ s, D₂ (s + 1) = f₂ (D₂ s)) :
    ∃ g ρ : GTilde, f₂ = g * (ρ * f) * g⁻¹ ∧ GTilde.IsRotLift (2 * Real.pi - θ) ρ ∧ ∀ y, y ≤ ρ y ∧ ρ y < y + 1 := by
  obtain ⟨-, -, E', D', ρ, h1, h2, -, h4, h5, h6⟩ := S.circle_increasing hP hD hf
  obtain rfl : E₂ = E' := funext fun s => Subtype.ext ((hE₂ s).trans (h1 s).symm)
  obtain ⟨g, hg⟩ := exists_eq_comp S.recut.isSingularHSSurface h2 hP₂
  refine ⟨g, ρ, ?_, h5, h6⟩
  refine (existsUnique_holonomy S.recut.isSingularHSSurface hP₂).unique hf₂ fun s => ?_
  rw [hg, hg, h4, GTilde.coe_mul_apply _ g⁻¹, GTilde.inv_apply_apply, GTilde.coe_mul_apply g]

/-- **Every pair `(E, D₂)` for `A′`** has `D₂` onto as soon as `D` is onto. -/
theorem surjective_of_pair (hP : IsHypSidePair A Z H b₀ E D) (hs : Function.Surjective D) {E₂ : ℝ → U} {D₂ : ℝ → ℝ}
    (hE₂ : ∀ s, (E₂ s : M) = E s)
    (hP₂ : IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E₂ D₂) : Function.Surjective D₂ := by
  obtain ⟨-, -, E', D', h1, h2, h3⟩ := S.exists_surjective hP
  obtain rfl : E₂ = E' := funext fun s => Subtype.ext ((hE₂ s).trans (h1 s).symm)
  obtain ⟨g, hg⟩ := exists_eq_comp S.recut.isSingularHSSurface h2 hP₂
  intro y
  obtain ⟨s, hs'⟩ := h3 hs (g⁻¹ y)
  exact ⟨s, by rw [hg, hs', GTilde.apply_inv_apply]⟩

end IsCircleRecut

/-- **`θ = 2π`: `ρ = 1`**, the holonomy is unchanged. -/
theorem IsCircleRecut.holonomy_two_pi (S : IsCircleRecut A Z H b₀ x F (2 * Real.pi) a' a b b' t₁ t₂ j U A' h)
    (hP : IsHypSidePair A Z H b₀ E D) (hD : StrictMono D) {f : GTilde} (hf : ∀ s, D (s + 1) = f (D s)) :
    ∃ (E' : ℝ → U) (D' : ℝ → ℝ), (∀ s, (E' s : M) = E s) ∧
      IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' ∧ ∀ s, D' (s + 1) = f (D' s) := by
  obtain ⟨E', D', q, h1, h2, -, h4, -⟩ := S.exists_pair_of_strictMono hP hD hf
  rw [sub_self, GTilde.rot_zero, mul_one, mul_inv_cancel, one_mul] at h4
  exact ⟨E', D', h1, h2, h4⟩

end Main

/-! ## 8. Instances -/

section Instances

variable {M : Type*} [TopologicalSpace M] {X : HS 2} {A : SingularHSStructure M} {x : M}
  {F : TFrame X} {θ δ : ℝ} {Q : ℝ × ℝ → M} {b₀ : Bool}

/-- The map `pol F v ↦ Q v` on a sector, `Q` polar coordinates at a cone point: `ConePolar.exists_sectorMap` with its values. -/
theorem exists_sectorMap (hQ : ConeRecut.ConePolar A x F θ δ Q) {a' b' t₂ : ℝ}
    (hθ : b' - a' ≤ θ) (hπ : b' - a' ≤ 2 * Real.pi) (h2 : t₂ ≤ δ) :
    ∃ j : HS 2 → M, IsHSMap A (sector F (Ioo a' b') t₂) j ∧ InjOn j (sector F (Ioo a' b') t₂) ∧
      Tendsto j (𝓝[sector F (Ioo a' b') t₂] X) (𝓝 x) ∧ ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', j (pol F v) = Q v := by
  set φ₀ := (a' + b') / 2
  set j : HS 2 → M := fun y => Q (ConeRecut.polInv F φ₀ y)
  have hj : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', j (pol F v) = Q v := fun v hv => by
    show Q (ConeRecut.polInv F φ₀ (pol F (v.1, v.2))) = _
    rw [ConeRecut.polInv_pol_of_lt F (hQ.lt_pi ⟨hv.1.1, hv.1.2.trans_le h2⟩) (by
      rw [abs_lt]; constructor <;> simp only [φ₀] <;> linarith [hv.2.1, hv.2.2])]
  have hev : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', ∀ᶠ w in 𝓝 v, j (pol F w) = Q w := fun v hv => by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hv] with w hw using hj w hw
  refine ⟨j, ⟨?_, ?_⟩, ?_, ?_, hj⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hvδ : v.1 ∈ Ioo 0 δ := ⟨hv.1.1, hv.1.2.trans_le h2⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← ConeRecut.map_pol_nhds F (hQ.lt_pi hvδ), tendsto_map'_iff, hj v hv]
    exact ((hQ.reads v hvδ).cont.tendsto).congr' ((hev v hv).mono fun _ h => h.symm)
  · rintro _ ⟨v, hv, rfl⟩
    have hvδ : v.1 ∈ Ioo 0 δ := ⟨hv.1.1, hv.1.2.trans_le h2⟩
    have hR := hQ.reads v hvδ
    rw [hj v hv]
    refine ⟨hR.reg, fun e he hve => ?_⟩
    obtain ⟨g, hg⟩ := hR.read e he hve
    refine ⟨g, Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
    rw [← ConeRecut.map_pol_nhds F (hQ.lt_pi hvδ), eventually_map]
    filter_upwards [hg, hev v hv] with w a b
    rw [b, a]
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hj v hv, hj w hw] at h
    exact congrArg (pol F) (hQ.injOn (J := Q) (c := 0) (W := Ioo 0 t₂ ×ˢ Ioo a' b')
      (fun v hv => ⟨hv.1.1, hv.1.2.trans_le h2⟩) (fun v _ => by rw [add_zero])
      (fun v hv w hw => by
        rw [abs_lt]; constructor <;> linarith [hv.2.1, hv.2.2, hw.2.1, hw.2.2]) hv hw h)
  · intro N hN
    obtain ⟨ε, hε, -, hsub⟩ := hQ.small N hN
    have h1 : {y | hgt F y < ε} ∈ 𝓝 X := (isOpen_lt (ConeRecut.continuous_hgt F) continuous_const).mem_nhds
      (by show hgt F X < ε; rw [(ConeRecut.hgt_eq_zero_iff F).2 rfl]; exact hε)
    rw [mem_map]
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hy hyS
    obtain ⟨v, hv, rfl⟩ := hyS
    show j (pol F v) ∈ N
    rw [hj v hv]
    have h3 := ConeRecut.hgt_pol F (Ioo_subset_Icc_self (hQ.lt_pi ⟨hv.1.1, hv.1.2.trans_le h2⟩)) v.2
    exact hsub v ⟨hv.1.1, by rw [← h3]; exact hy⟩

/-- **The circle about a cone point.** `Q` polar coordinates of radius `> π/4` at a point `x` of `ℍ²_b(Σ)`, of total angle `θ ≤ 2π`;
`H` the region of `x`. The circle of height `π/4` has the hyperbolic-side pair `E s = Q (π/4, θ s)`, `D s = θ s/2π`. -/
theorem isHypSidePair_conePolar (hA : IsSingularHSSurface M A) (hQ : ConeRecut.ConePolar A x F θ δ Q)
    (hX : X ∈ HS.piece 2 (hypPiece b₀)) (hx : x ∈ A.hypPart b₀) (hδ : Real.pi / 4 < δ) (hθ : θ ≤ 2 * Real.pi) :
    IsHypSidePair A (range fun s : ℝ => Q (Real.pi / 4, θ * s)) (connectedComponentIn (A.hypPart b₀) x) b₀
      (fun s => Q (Real.pi / 4, θ * s)) fun s => θ * s / (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have hθ0 := hQ.θ_pos
  have hH : connectedComponentIn (A.hypPart b₀) x ∈ A.hypRegions b₀ := ⟨x, hx, rfl⟩
  -- the points of height `< π/4` are in `H`
  have hQH : ∀ v : ℝ × ℝ, v.1 ∈ Ioo 0 (Real.pi / 4) → Q v ∈ connectedComponentIn (A.hypPart b₀) x := by
    obtain ⟨ε, hε, -, hsub⟩ := hQ.small _ ((hA.isOpen_of_mem_hypRegions hH).mem_nhds (mem_connectedComponentIn hx))
    set m := min (ε / 2) (Real.pi / 8)
    have hm0 : 0 < m := lt_min (by linarith) (by linarith)
    have hm1 : m ≤ ε / 2 := min_le_left _ _
    have hm2 : m ≤ Real.pi / 8 := min_le_right _ _
    have h1 : Q (m, 0) ∈ connectedComponentIn (A.hypPart b₀) x := hsub (m, 0) ⟨hm0, by show m < ε; linarith⟩
    intro v hv
    rw [connectedComponentIn_eq h1]
    refine IsPreconnected.subset_connectedComponentIn (s := Q '' (Ioo 0 (Real.pi / 4) ×ˢ univ))
      ((isPreconnected_Ioo.prod isPreconnected_univ).image _ fun w hw =>
        (hQ.reads w ⟨hw.1.1, hw.1.2.trans hδ⟩).cont.continuousWithinAt)
      ⟨(m, 0), ⟨⟨hm0, by show m < _; linarith⟩, trivial⟩, rfl⟩ ?_ ⟨v, ⟨hv, trivial⟩, rfl⟩
    rintro _ ⟨w, hw, rfl⟩
    have hR := hQ.reads w ⟨hw.1.1, hw.1.2.trans hδ⟩
    obtain ⟨e, he, hwe⟩ := A.exists_chart hR.reg
    obtain ⟨g, hg⟩ := hR.read e he hwe
    refine Or.inl ⟨e, he, hwe, ?_⟩
    rw [hg.self_of_nhds, HS.smul_mem_piece_iff]
    exact (ConeRecut.pol_mem_hypPiece_iff F hX hw.1.1.le (by linarith [hw.1.2]) w.2).2 hw.1.2
  obtain ⟨g₀, hg₀⟩ := exists_angle F hX
  have hmem : ∀ s : ℝ, (Real.pi / 4, θ * s).1 ∈ Ioo 0 δ := fun s => ⟨by positivity, hδ⟩
  have key : IsHypSidePair A (range fun s : ℝ => Q (Real.pi / 4, θ * s)) (connectedComponentIn (A.hypPart b₀) x) b₀
      (fun s => Q (Real.pi / 4, θ * s)) fun s => g₀ (θ * s / (2 * Real.pi)) := by
    refine ⟨continuous_iff_continuousAt.2 fun s => ?_, rfl, fun s t => ?_, (GTilde.continuous g₀).comp (by fun_prop), fun s => ?_⟩
    · exact ContinuousAt.comp (g := Q) (f := fun s : ℝ => (Real.pi / 4, θ * s)) (hQ.reads _ (hmem s)).cont (by fun_prop)
    · rw [hQ.eq_iff _ _ (hmem s) (hmem t)]
      constructor
      · rintro ⟨-, n, hn⟩
        exact ⟨n, mul_left_cancel₀ hθ0.ne' (by simp only at hn; linarith)⟩
      · rintro ⟨n, hn⟩
        exact ⟨rfl, n, by show θ * s = θ * t + n * θ; rw [← hn]; ring⟩
    · set τ := min δ (Real.pi / 2)
      have hτ : Real.pi / 4 < τ := lt_min hδ (by linarith)
      obtain ⟨k, hk, hki, -, hkQ⟩ := exists_sectorMap (t₂ := τ) hQ (a' := θ * s - θ / 2) (b' := θ * s + θ / 2)
        (by linarith) (by linarith) (min_le_left _ _)
      have hNo : IsOpen (sector F (Ioo (θ * s - θ / 2) (θ * s + θ / 2)) τ) :=
        ConeRecut.isOpen_sector F isOpen_Ioo ((min_le_left _ _).trans hQ.δ_le)
      refine ⟨_, k, hNo, ?_, hk.1.mono inter_subset_left, hki.mono inter_subset_left, hk.mono inter_subset_left, ?_, ?_⟩
      · show bdPt b₀ (g₀ _) ∈ _
        rw [hg₀]; exact pol_mem_sector hτ ⟨by linarith, by linarith⟩
      · rintro _ ⟨⟨v, hv, rfl⟩, hvH⟩
        rw [hkQ v hv]
        have h3 : v.1 < 3 * Real.pi / 4 := by linarith [hv.1.2, min_le_right δ (Real.pi / 2)]
        exact hQH v ⟨hv.1.1, (ConeRecut.pol_mem_hypPiece_iff F hX hv.1.1.le h3 v.2).1 hvH⟩
      · filter_upwards [(show ContinuousAt (fun s : ℝ => θ * s) s by fun_prop).preimage_mem_nhds
          (Ioo_mem_nhds (show θ * s - θ / 2 < θ * s by linarith) (show θ * s < θ * s + θ / 2 by linarith))] with t ht
        show k (bdPt b₀ (g₀ _)) = _
        rw [hg₀, hkQ (Real.pi / 4, θ * t) ⟨⟨by positivity, hτ⟩, ht⟩]
  have := isHypSidePair_smul key g₀⁻¹
  simp only [GTilde.inv_apply_apply] at this
  exact this

/-- `q R̃(2π − θ) q⁻¹ R̃(θ) = δ` if `q` is a rotation lift. -/
theorem rot_conj_mul (c θ : ℝ) : GTilde.rot c * GTilde.rot (2 * Real.pi - θ) * (GTilde.rot c)⁻¹ * GTilde.rot θ = GTilde.delta := by
  rw [rot_inv, ← GTilde.rot_add, ← GTilde.rot_add, ← GTilde.rot_add, ← GTilde.rot_two_pi]
  congr 1; ring

/-- **Instance, every cone angle `θ ∈ ]0, 2π]` and both signs `b`**: the suspension of the elliptic circle of cone angle `θ` at a point `X ∈ ℍ²_b`, `x = p̄`,
`H` a region with `p̄ ∈ H` and compact closure, `(E, D)` a hyperbolic-side pair for `Z`, `I′ = ]θ/8, 3θ/4[`, `I = [θ/4, θ/2]`, `t₁ = 1`, `t₂ = 2`. All the hypotheses
hold at once, with the clause on `j(S(I′, t₂)) ∩ Z` as in the title; `D` is increasing and onto, and `f = R̃(θ)`; the same pair run backwards
has `D` decreasing; after the re-cut `f′ = δ`. In the proof `Z` is the circle of height `π/4` about `p̄` and `D s = θ s/2π`. -/
theorem instance_elliptic (b₀ : Bool) (hX : X ∈ HS.piece 2 (hypPiece b₀)) (hθ0 : 0 < θ) (hθ : θ ≤ 2 * Real.pi) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      C.pt = X ∧ C.coneAngle = θ ∧
      ∃ (F : TFrame X) (j : HS 2 → BiSusp L) (Z H : Set (BiSusp L)) (E : ℝ → BiSusp L) (D : ℝ → ℝ)
        (U : TopologicalSpace.Opens (BiSusp L)) (A' : SingularHSStructure U) (h : ℝ ≃ₜ ℝ),
        IsCircleRecut Δ.suspStructure Z H b₀ (BiSusp.north L) F θ (θ / 8) (θ / 4) (θ / 2) (3 * θ / 4) 1 2 j U A' h ∧
        j '' sector F (Ioo (θ / 8) (3 * θ / 4)) 2 ∩ Z =
          j '' (sector F (Ioo (θ / 8) (3 * θ / 4)) 2 ∩ HS.piece 2 (bdPiece b₀)) ∧
        IsCompact (closure H) ∧ IsHypSidePair Δ.suspStructure Z H b₀ E D ∧ StrictMono D ∧ Function.Surjective D ∧
        (∀ s, D (s + 1) = GTilde.rot θ (D s)) ∧
        (IsHypSidePair Δ.suspStructure Z H b₀ (fun s => E (-s)) (fun s => D (-s)) ∧ StrictAnti fun s => D (-s)) ∧
        ∃ (E' : ℝ → U) (D' : ℝ → ℝ), (∀ s, (E' s : BiSusp L) = E s) ∧
          IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' ∧
          (∀ s, D' (s + 1) = GTilde.delta (D' s)) ∧ Function.Surjective D' := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  obtain ⟨L, _, C, hpt, hca, -⟩ := exists_elliptic_coneAngle (minkQ_lt_zero_of_mem_hypPiece hX) hθ0
  subst hpt
  haveI := C.nonempty
  haveI := C.t2Space_susp
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece hX)
  obtain ⟨Q, hQ, -⟩ := ConeRecut.exists_conePolar_susp Δ F
  rw [hca] at hQ
  have hA := Δ.isSingularHSSurface
  have hxH : BiSusp.north L ∈ Δ.suspStructure.hypPart b₀ := Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hX⟩
  have hP := isHypSidePair_conePolar hA hQ hX hxH (by linarith) hθ
  obtain ⟨j, hj, hji, hjx, hjQ⟩ := exists_sectorMap hQ (a' := θ / 8) (b' := 3 * θ / 4) (t₂ := 2) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨U, A', h, hR⟩ := ConeRecut.exists_isConeRecut hA Δ.isApexLink_north hX (by rw [hca]; exact hθ) hX F
    (a' := θ / 8) (a := θ / 4) (b := θ / 2) (b' := 3 * θ / 4) (by linarith) (by linarith) (by linarith)
    (by rw [hca]; linarith) (t₁ := 1) one_pos one_lt_two (by linarith) hj hji hjx
  rw [hca] at hR
  have hjE : ∀ φ ∈ Ioo (θ / 8) (3 * θ / 4), j (pol F (Real.pi / 4, φ)) = Q (Real.pi / 4, φ) := fun φ hφ =>
    hjQ (Real.pi / 4, φ) ⟨⟨by positivity, by show Real.pi / 4 < 2; linarith⟩, hφ⟩
  have harc : ∀ φ ∈ Ioo (θ / 8) (3 * θ / 4), j (pol F (Real.pi / 4, φ)) ∈ range fun s : ℝ => Q (Real.pi / 4, θ * s) :=
    fun φ hφ => ⟨φ / θ, by rw [hjE φ hφ]; show Q (_, θ * (φ / θ)) = _; rw [mul_div_cancel₀ _ hθ0.ne']⟩
  have S : IsCircleRecut Δ.suspStructure (range fun s : ℝ => Q (Real.pi / 4, θ * s))
      (connectedComponentIn (Δ.suspStructure.hypPart b₀) (BiSusp.north L)) b₀ (BiSusp.north L) F θ (θ / 8) (θ / 4) (θ / 2)
      (3 * θ / 4) 1 2 j U A' h :=
    ⟨hA, hX, ⟨_, hxH, rfl⟩, mem_connectedComponentIn hxH, hθ, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, one_lt_two, by linarith, hj, hji, harc, hR⟩
  have hDm : StrictMono fun s : ℝ => θ * s / (2 * Real.pi) := fun s t hst => by
    show θ * s / _ < θ * t / _; gcongr
  have hDs : Function.Surjective fun s : ℝ => θ * s / (2 * Real.pi) := fun y => ⟨y * (2 * Real.pi) / θ, by field_simp⟩
  have hDf : ∀ s : ℝ, θ * (s + 1) / (2 * Real.pi) = GTilde.rot θ (θ * s / (2 * Real.pi)) := fun s => by
    rw [GTilde.rot_apply]; ring
  obtain ⟨E', D', q, h1, h2, -, h4, σ, hσ, h5⟩ := S.exists_pair_of_strictMono hP hDm hDf
  -- `q` is a rotation lift
  obtain ⟨c, rfl⟩ : ∃ c, q = GTilde.rot c := by
    set u : ℝ → ℝ := fun φ => (θ * σ φ - φ) / θ with hu
    have huc : Continuous u := by fun_prop
    have hun : ∀ φ ∈ Ioo (θ / 4) (θ / 2), ∃ n : ℤ, u φ = n := fun φ hφ => by
      have h6 := (h5 φ (Ioo_subset_Icc_self hφ)).1
      rw [hjE φ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩] at h6
      obtain ⟨-, n, hn⟩ := (hQ.eq_iff _ _ ⟨by positivity, by show Real.pi / 4 < Real.pi; linarith⟩
        ⟨by positivity, by show Real.pi / 4 < Real.pi; linarith⟩).1 h6
      refine ⟨n, ?_⟩
      simp only at hn
      simp only [hu]; rw [hn]; field_simp; ring
    have hφ₀ : 3 * θ / 8 ∈ Ioo (θ / 4) (θ / 2) := ⟨by linarith, by linarith⟩
    obtain ⟨n, hn⟩ := hun _ hφ₀
    have hV : ∀ᶠ φ in 𝓝 (3 * θ / 8), u φ = n ∧ φ ∈ Ioo (θ / 4) (θ / 2) := by
      have h7 : ∀ᶠ φ in 𝓝 (3 * θ / 8), |u φ - n| < 1 :=
        (show Continuous fun φ => |u φ - n| by fun_prop).continuousAt.eventually (isOpen_Iio.mem_nhds (by
          show |u _ - n| < 1; rw [hn, sub_self, abs_zero]; exact one_pos))
      filter_upwards [h7, isOpen_Ioo.mem_nhds hφ₀] with φ h8 h9
      obtain ⟨m, hm⟩ := hun φ h9
      rw [hm, ← Int.cast_sub] at h8
      have := AnnulusFullTurn.int_eq_zero_of_abs h8
      exact ⟨by rw [hm]; exact_mod_cast (by omega : m = n), h9⟩
    obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hV
    refine ⟨n * θ, GTilde.eq_of_eqOn (isOpenMap_div V hVo) ⟨_, mem_image_of_mem _ hV0⟩ ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨h7, h8⟩ := hV φ hφ
    show q (φ / (2 * Real.pi)) = GTilde.rot (n * θ) (φ / (2 * Real.pi))
    rw [← (h5 φ (Ioo_subset_Icc_self h8)).2, GTilde.rot_apply, ← h7]
    simp only [hu]; field_simp; ring
  rw [rot_conj_mul] at h4
  refine ⟨L, inferInstance, C, Δ, rfl, hca, F, j, _, _, _, _, U, A', h, S, ?_, isClosed_closure.isCompact, hP, hDm, hDs, hDf,
    ⟨isHypSidePair_reverse hP, fun s t hst => hDm (neg_lt_neg hst)⟩, E', D', h1, h2, h4,
    surjective_of_lt h2.contD h4 GTilde.lt_delta_apply⟩
  -- the clause on `Z`
  apply Subset.antisymm
  · rintro _ ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, s, hs⟩
    refine ⟨pol F v, ⟨⟨v, hv, rfl⟩, ?_⟩, rfl⟩
    rw [hjQ v hv] at hs
    have h6 := ((hQ.eq_iff _ _ ⟨by positivity, by show Real.pi / 4 < Real.pi; linarith⟩
      ⟨hv.1.1, hv.1.2.trans (by linarith)⟩).1 hs).1
    exact (ConeRecut.pol_mem_bdPiece_iff F hX hv.1.1.le (hv.1.2.trans (by linarith)) v.2).2 h6.symm
  · rintro _ ⟨_, ⟨⟨v, hv, rfl⟩, hvb⟩, rfl⟩
    refine ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
    have h6 : v.1 = Real.pi / 4 :=
      (ConeRecut.pol_mem_bdPiece_iff F hX hv.1.1.le (hv.1.2.trans (by linarith)) v.2).1 hvb
    rw [show v = (Real.pi / 4, v.2) from Prod.ext h6 rfl]
    exact harc v.2 hv.2

/-- For the cone angle `π` of the title, `f = R̃(π)` is the translation by `1/2`. -/
theorem rot_pi_apply (y : ℝ) : GTilde.rot Real.pi y = y + 1 / 2 := by
  rw [GTilde.rot_apply]; congr 1; field_simp

end Instances

end GX.ConeRecutCircle
