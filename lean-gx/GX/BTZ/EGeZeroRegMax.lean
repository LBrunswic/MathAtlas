import GX.BTZ.EGeZeroSpearFamily

/-!
# btz § 2.3, l.1078: `reg_{>0}(M)` is globally hyperbolic, `𝔼_{A*}`-maximal and Cauchy-complete, for every `𝔼_A`-manifold `M`

Target `T-btz-egezero-abs-max` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`, N77). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard
axioms, no added hypothesis, no hypothesis stands for a theorem.

* **`btzprop:abs_max`** — l.1078–1082, in a corrected form (DEC-364): `btzprop_abs_max`, for every set `A` of angles, massive particles and BTZ lines, `M` connected or not, « `𝔼_{A*}`-maximal »
  being the corrected notion of DEC-364.

> We give ourselves $A\subset \RR_+$ and $A^*:=A\setminus \{0\}$. Let $M$ be a globally hyperbolic Cauchy-compact $\mass{A}$-manifold. If $M$ is
> Cauchy-maximal then $\reg_{>0}(M)$ is globally hyperbolic $\mass{A^*}$-maximal and Cauchy-complete. (l.1078–1081)

## Main declarations

* `btzprop_abs_max`: the proposition. Its last clause: for each smooth space-like compact Cauchy surface `Σ` of `M` there is a complete one `Σ*` of `reg_{>0}(M)`
  with the same massive points, equal to `Σ` near each of them (DEC-365 (c)).
* `isEAMaximalOver_reg`, `isEAMaximal_reg`: the maximality alone, for any compact Cauchy surface, smooth or not. `false_of_letter`: with l.1044 as printed, no
  condition on the components of the targets, the maximality is false for every `M` of l.1078, so the proposition is false as printed.
* `exists_pushout`: the push-out `M̄` of l.1095 is a globally hyperbolic `𝔼_A`-manifold, `M` Cauchy-maximal, not asked Cauchy-compact.
* `MixedData.isCompact_diamond`: the mixed diamonds of l.1104–1115. `vertical_noLimit`: a vertical null line of a chart into `𝔼₀` has no limit out of `sing₀`.
* `exists_instance`, `exists_instance_pushout`.

**The proof.** « Globally hyperbolic » is `btzrem_reg_GH`; `Σ*` is that of `GX/BTZ/EGeZeroSpearFamily.lean`, `Σ` changed in the spears, and not the extension of a circle by
`lem:curve_extension` (l.1091). The maximality is proved as printed but for the mixed diamond `J(p, q)`, `p` a BTZ point and `q` not one. L.1108 takes for `K'` the points of `∂𝒮` in `J⁻(q)`, and
says it is compact since `∂𝒮` is closed; `∂𝒮` is closed in `M`, not a priori in `M̄`, where points of the shaft with `τ → ∞` could converge to a point of `N`
that is not in `M`. L.1109–1111 uses the same for `𝒮`: else a past curve from `q` could enter `𝒮` elsewhere than through `∂𝒮`, and `t₀` would not be defined.
So one has to prove that the BTZ line of `p` leaves `J⁻(q)` (`MixedData.exists_bound_axis`). If not, by compactness of the circle a whole vertical null line `τ ↦ (τ, z)`,
`z ≠ 0`, is below a point of `N` (`MixedData.false_of_high`), so it has a limit in `N`. Near a regular limit `τ` is an affine parameter of the line in a flat chart; near a
massive one, the time `t` of `𝔼_α` is affine in `τ`, with a constant slope that is not `0`: in the two cases the line goes to infinity, a contradiction. Then the
spear is cut at a lid `τ = T` above this bound, and the union of l.1113 holds with a compact `K'` (`exit`, `MixedData.isCompact_diamond`). For the flat `N` and
`𝔼₀`-manifolds this is `GX.E0MixedDiamond.isCompact_diamond_mixed`; massive points in `N` are new here.

## Hypothesis checklist

| paper | here |
|---|---|
| `A ⊂ ℝ₊`, `A* = A ∖ {0}` | ✓ every `A : Set ℝ`; the types are `≥ 0` by `IsSpacetime` |
| `𝔼_A`-manifold (l.261–273) | ✓ `IsSpacetime C`, `IsEManifold M A`; not asked connected; ⚠ reading: « embeds » is « as an open subset » (DEC-350) |
| globally hyperbolic (l.224) | ⚠ reading: causal, with compact diamonds (DEC-358), for `M`, `reg_{>0}(M)` and `N` |
| Cauchy-compact (l.227) | ✓ `GX.SmoothCauchy.IsSmoothCauchyCompact`, smooth at the massive and BTZ points too (DEC-365); for the maximality, any compact Cauchy surface |
| Cauchy-maximal (l.233–234) | ✓ `GX.E0Class.IsCauchyMaximal C A` |
| `reg_{>0}(M)` (l.273, l.596) | ✓ an open set `O` equal to `regType M {β \| 0 < β}`, with the structure and the causality of `M` |
| `𝔼_{A*}`-maximal (l.1044) | ⚠ corrected (DEC-364): each component of `N` meets the image (`IsEAMaximalOver`), and for `M` connected, `N` connected (`IsEAMaximal`) |
| Cauchy-complete (l.227) | ✓ `GX.SmoothCauchy.IsSmoothCauchyComplete`, smooth at the massive points too (DEC-365) |

## SCOPE (disclosed)

* « Space-like » at a massive point of `Σ`: nothing is asked (DEC-365 (c)); the last clause carries any condition there from `Σ` to `Σ*`.
* The carrier of `M` is in `Type`, as in `IsCauchyMaximal`; the targets `N` are in any universe.
* `exists_instance` has massive points and no BTZ point, and there `reg_{>0}(M) = M`. The case with a BTZ line, in which the push-out is needed, is covered by
  `GX.LevelFour.exists_level_four_maximal`, six BTZ lines and no massive point; no Cauchy-compact instance has both. `exists_instance_pushout` has a BTZ line and a massive
  line, `M` connected, for the hypotheses of `exists_pushout`, with `N = reg_{>0}(M)`; no instance has an `N` that is larger.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real ContDiff

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v w

namespace EGeZeroRegMax

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality EGeZeroSpears EGeZeroExtensions
open E0 (rad fcoord)
open E0Spear (le_vertical_top)
open Causal (Gluing)

attribute [local instance] causalStr

/-! ## 1. A chart into `𝔼₀`: relations, and the exit of a truncated spear -/

section Chart

variable {P : Type u} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P] {D : Causal.Causality P} {e : OpenPartialHomeomorph P (ℝ × ℂ)}

/-- The relation of the domain of a chart into `𝔼₀` is that of its target. -/
theorem le_symm_iff (hD : IsSpacetime D) (he : IsEChart none e) {x y : E0} (hx : x ∈ e.target) (hy : y ∈ e.target) :
    D.le ⟨e.source, e.open_source⟩ (e.symm x) (e.symm y) ↔ E0.causality.le ⟨e.target, e.open_target⟩ x y := by
  obtain ⟨e₁, he₁, hs, h1⟩ := exists_isAEChart he ⟨_, e.map_target hx⟩
  obtain ⟨C', hC', huniq, -⟩ := Causal.EModelsBPrime.massA_singular_all (isEManifold_nonneg_iff.1 hD.isEManifold)
  obtain rfl := huniq D hD.absolutelyMinimal (isNatural_iff.1 hD.isNatural)
  have h2 := hC'.2.1 none e₁ he₁
  have hUs : (⟨e.source, e.open_source⟩ : Opens P) ≤ Causal.chartSource e₁ := fun z hz => by
    show _ ∈ e₁.source
    rw [hs]; exact hz
  have h3 : ∀ z ∈ e.target, e₁ (e.symm z) = z := fun z hz => by
    rw [h1 _ (e.map_target hz), e.right_inv hz]
    exact co.apply_symm_apply z
  have himg : Causal.chartImage e₁ (⟨e.source, e.open_source⟩ : Opens P) = ⟨e.target, e.open_target⟩ := by
    apply SetLike.coe_injective
    rw [Causal.coe_chartImage_of_le hUs]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have := h3 (e w) (e.map_source hw)
      rw [e.left_inv hw] at this
      rw [this]; exact e.map_source hw
    · exact fun hz => ⟨_, e.map_target hz, h3 z hz⟩
  have h4 := (h2 _ hUs _ (e.map_target hx) _ (e.map_target hy)).1
  rwa [himg, h3 x hx, h3 y hy] at h4

/-- In `𝔼₀`: a relation from a point of `𝒬 = J⁺(v, 0, 0) ∩ {r ≤ ρ, τ ≤ T}` to a point out of `𝒬` goes through the wall `{r = ρ}` or the lid `{τ = T}` of `𝒬`. -/
theorem exists_exit {O : Opens E0} {x y : E0} {v ρ T : ℝ} (h : E0.causality.le O x y) (hx : x ∈ E0Spear.spear v ρ ∩ {x : E0 | x.1 ≤ T})
    (hy : y ∉ E0Spear.spear v ρ ∩ {x : E0 | x.1 ≤ T}) :
    ∃ c ∈ E0Spear.spear v ρ ∩ {x : E0 | x.1 ≤ T}, (rad c = ρ ∨ c.1 = T) ∧ E0.causality.le O x c ∧ E0.causality.le O c y := by
  obtain ⟨γ, hγ, h0, h1⟩ := (E0.causallyArcConnected O le_top x y).1.1 h
  have hx1 : v ≤ fcoord x := hx.1.1
  have hx2 : rad x ≤ ρ := hx.1.2
  have hx3 : x.1 ≤ T := hx.2
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, E0.causality.le O x (γ t) ∧ E0.causality.le O (γ t) y := fun t ht =>
    ⟨by rw [← h0]; exact hγ.le_of_le le_rfl ht.1 ht.2, by rw [← h1]; exact hγ.le_of_le ht.1 ht.2 le_rfl⟩
  have hc : ContinuousOn (fun t => max (rad (γ t) - ρ) ((γ t).1 - T)) (Icc 0 1) :=
    ((show Continuous (fun x : E0 => max (rad x - ρ) (x.1 - T)) by unfold rad; fun_prop)).comp_continuousOn
      (hγ.continuousOn E0.causality.isRelFamily_le)
  have hy' : 0 ≤ max (rad y - ρ) (y.1 - T) := by
    by_contra hlt
    obtain ⟨h2, h3⟩ := max_lt_iff.1 (not_le.1 hlt)
    exact hy ⟨⟨hx1.trans (E0.calculus_le h).2.2.2.2.1, by linarith⟩, show y.1 ≤ T by linarith⟩
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc zero_le_one hc (show (0 : ℝ) ∈ Icc _ _ from
    ⟨by rw [h0]; exact max_le (by linarith) (by linarith), by rw [h1]; exact hy'⟩)
  simp only at htv
  have h2 := le_max_left (rad (γ t) - ρ) ((γ t).1 - T)
  have h3 := le_max_right (rad (γ t) - ρ) ((γ t).1 - T)
  rw [htv] at h2 h3
  refine ⟨γ t, ⟨⟨hx1.trans (E0.calculus_le (hle t ht).1).2.2.2.2.1, by linarith⟩, show (γ t).1 ≤ T by linarith⟩, ?_, (hle t ht).1, (hle t ht).2⟩
  rcases max_choice (rad (γ t) - ρ) ((γ t).1 - T) with h4 | h4
  · left; linarith
  · right; linarith

/-- **Exit from a truncated spear** (l.1110–1113): the spear is cut at the lid `τ = T`, so that its image is compact, hence closed in `P`. -/
theorem exit (hD : IsSpacetime D) (he : IsEChart none e) {v ρ T : ℝ} (hs : E0Spear.spear v ρ ⊆ e.target) {a : E0}
    (ha : a ∈ E0Spear.spear v ρ ∩ {x : E0 | x.1 ≤ T}) {b : P} (hb : b ∉ e.symm '' (E0Spear.spear v ρ ∩ {x : E0 | x.1 ≤ T}))
    (hab : D.le ⊤ (e.symm a) b) : ∃ c ∈ E0Spear.spear v ρ ∩ {x : E0 | x.1 ≤ T}, (rad c = ρ ∨ c.1 = T) ∧ E0.causality.le ⊤ a c ∧ D.le ⊤ (e.symm c) b := by
  haveI := hD.t2
  set Q := E0Spear.spear v ρ ∩ {x : E0 | x.1 ≤ T} with hQ
  have hQt : Q ⊆ e.target := inter_subset_left.trans hs
  have hK : IsClosed (e.symm '' Q) := ((E0Spear.isCompact_spear_inter_le v ρ T).image_of_continuousOn (e.continuousOn_symm.mono hQt)).isClosed
  let A : Opens P := ⟨e.source, e.open_source⟩
  let B : Opens P := ⟨(e.symm '' Q)ᶜ, hK.isOpen_compl⟩
  let good : P → Prop := fun p => ∀ x ∈ Q, e.symm x = p → ∃ c ∈ Q, (rad c = ρ ∨ c.1 = T) ∧ E0.causality.le ⊤ x c ∧ D.le ⊤ (e.symm c) b
  have step : ∀ p q, (∃ O ∈ ({A, B} : Set (Opens P)), D.le (⊤ ⊓ O) p q) → D.le ⊤ q b → good q → good p := by
    rintro p q ⟨O, hO, hpq⟩ hqb hq x hx rfl
    rw [top_inf_eq] at hpq
    rcases hO with rfl | rfl
    · have hqs : q ∈ e.source := D.le_mem_right hpq
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.target, e.symm y = q := ⟨e q, e.map_source hqs, e.left_inv hqs⟩
      have hxy := (le_symm_iff hD he (hQt hx) hy).1 hpq
      by_cases hyQ : y ∈ Q
      · obtain ⟨c, hc, h1, h2, h3⟩ := hq y hyQ rfl
        exact ⟨c, hc, h1, E0.causality.le_trans (E0.causality.le_mono le_top hxy) h2, h3⟩
      · obtain ⟨c, hc, h1, h2, h3⟩ := exists_exit hxy hx hyQ
        exact ⟨c, hc, h1, E0.causality.le_mono le_top h2, D.le_trans (D.le_mono le_top ((le_symm_iff hD he (hQt hc) hy).2 h3)) hqb⟩
    · exact absurd ⟨x, hx, rfl⟩ (D.le_mem_left hpq)
  have hc := (D.glues ⊤ {A, B} (fun x _ => by
    by_cases hx : x ∈ e.symm '' Q
    · obtain ⟨x, hx, rfl⟩ := hx
      exact ⟨A, Or.inl rfl, e.map_target (hQt hx)⟩
    · exact ⟨B, Or.inr rfl, hx⟩) ⊤ le_rfl _ _).1 hab
  have hgb : good b := fun x hx h => absurd ⟨x, hx, h⟩ hb
  have hone : ∀ p q, (∃ O ∈ ({A, B} : Set (Opens P)), D.le (⊤ ⊓ O) p q) → D.le ⊤ p q := fun p q ⟨O, _, h⟩ => D.le_mono le_top h
  exact (Relation.TransGen.head_induction_on (motive := fun p _ => D.le ⊤ p b ∧ good p) hc
    (fun h => ⟨hone _ _ h, step _ _ h (D.le_refl trivial) hgb⟩) fun h _ ih => ⟨D.le_trans (hone _ _ h) ih.1, step _ _ h ih.1 ih.2⟩).2 a ha rfl

end Chart

/-! ## 2. A vertical null line has no limit out of `sing₀` -/

section NoLimit

open E0AbsMax.Mixed (vertU vertU_ne_zero btzPaperDev_vertical affine_noLimit)

/-- An isometry carries the affine line `D(σ, r, 0)` to an affine line. -/
theorem smul_dev_vertical (g : 𝐆) (σ σ' r : ℝ) : g • btzPaperDev (σ', r, 0) =
    g • btzPaperDev (σ, r, 0) + (σ' - σ) • (g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear vertU := by
  rw [btzPaperDev_vertical σ σ' r 0, Causal.Flat.isom_smul_def, Causal.Flat.isom_smul_def, add_comm, ← vadd_eq_add, AffineEquiv.map_vadd, vadd_eq_add,
    map_smul, add_comm]

/-- The time coordinate of the image of the null vector `(1, (1, 0))` is not `0`. -/
theorem fst_linear_vertU_ne_zero (g : 𝐆) : ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear vertU).1 ≠ 0 := by
  intro h
  have h1 : Causal.Flat.minkQ ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear vertU) = Causal.Flat.minkQ vertU := Causal.Flat.lorentz.minkQ_apply (Causal.Flat.linearPart g).2 _
  have h2 : Causal.Flat.minkQ vertU = 0 := by simp [Causal.Flat.minkQ, vertU, EuclideanSpace.norm_eq]
  rw [h2, Causal.Flat.minkQ, h] at h1
  have h3 : ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear vertU).2 = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear vertU).2])
  exact vertU_ne_zero ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear.injective ((Prod.ext h h3).trans (map_zero _).symm))

variable {P : Type u} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P] {e : OpenPartialHomeomorph P (ℝ × ℂ)}

/-- In flat charts a vertical line of a chart into `𝔼₀` is an affine line, parametrised by `τ`. -/
theorem eventually_vertical (he : IsEChart none e) {z : ℂ} (hz : z ≠ 0) {σ : ℝ} (hσ : ((σ, z) : ℝ × ℂ) ∈ e.target)
    {c : OpenPartialHomeomorph P 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 P) (hxc : e.symm (σ, z) ∈ c.source) :
    ∃ g : 𝐆, ∀ᶠ σ' in 𝓝 σ, c (e.symm (σ', z)) = g • btzPaperDev (σ', ‖z‖, 0) := by
  have h1 : e (e.symm (σ, z)) = (σ, z) := e.right_inv hσ
  obtain ⟨g, hg⟩ := EGeZeroAddParam.exists_flat_eq he (e.map_target hσ) (by rw [h1]; exact hz) hc hxc
  rw [h1] at hg
  have h2 : Continuous fun σ' : ℝ => ((σ', z) : ℝ × ℂ) := by fun_prop
  refine ⟨g, (h2.continuousAt.eventually hg).mono fun σ' h => ?_⟩
  rw [h]
  simp [flat, dev, cylAt, div_self hz]

/-- **No vertical null line of a chart into `𝔼₀` converges to a point that is not a BTZ point**, massive points included. Near a regular limit the line is affine
in a flat chart, and near a massive one its time coordinate `t` in `𝔼_α` is affine in `τ`, with a slope that is not `0` and does not vary; so it goes to `±∞`. -/
theorem vertical_noLimit (hP : IsEGeZeroManifold P) (he : IsEChart none e) {z : ℂ} (hz : z ≠ 0) {σ₀ : ℝ}
    (hmem : ∀ σ, σ₀ ≤ σ → ((σ, z) : ℝ × ℂ) ∈ e.target) {x₀ : P} (hx₀ : x₀ ∉ singType P 0) :
    ¬ Tendsto (fun σ : ℝ => e.symm (σ, z)) atTop (𝓝 x₀) := by
  haveI := hP.locallyConnectedSpace
  intro hlim
  by_cases hr : x₀ ∈ Reg 𝐆 𝐗 P
  · obtain ⟨c, hc, hxc⟩ := mem_support.1 hr
    obtain ⟨σ₁, hσ₁⟩ := eventually_atTop.1 (hlim.eventually (c.open_source.mem_nhds hxc))
    refine affine_noLimit (σ₁ := max σ₀ σ₁) (F := fun σ => c (e.symm (σ, z))) (fun σ hσ => ?_) _ ((c.continuousAt hxc).tendsto.comp hlim)
    obtain ⟨g, hg⟩ := eventually_vertical he hz (hmem σ ((le_max_left _ _).trans hσ.le)) hc (hσ₁ σ ((le_max_right _ _).trans hσ.le))
    refine ⟨(g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear vertU, fun h => fst_linear_vertU_ne_zero g (by rw [h]; rfl), hg.mono fun σ' h => ?_⟩
    rw [h, hg.self_of_nhds]; exact smul_dev_vertical g σ σ' _
  · obtain ⟨e', ⟨a, he'⟩, hxe⟩ := IsEGeZeroManifold.exists_chart hP x₀
    have hty := hasType_of_isEChart he' hxe
    rcases a with _ | θ
    · exact hx₀ ⟨hr, hty⟩
    have ha : (some θ : AIdx) ≠ twoPi := by
      rintro h
      refine hr ((he'.mem_reg_iff hxe).2 ?_)
      rw [h, reg_twoPi]; trivial
    obtain ⟨σ₁, hσ₁⟩ := eventually_atTop.1 (hlim.eventually (e'.open_source.mem_nhds hxe))
    refine affine_noLimit (σ₁ := max σ₀ σ₁) (F := fun σ => (e' (e.symm (σ, z))).1) (fun σ hσ => ?_) _
      ((continuous_fst.tendsto _).comp ((e'.continuousAt hxe).tendsto.comp hlim))
    have ht := hmem σ ((le_max_left _ _).trans hσ.le)
    have hs := hσ₁ σ ((le_max_right _ _).trans hσ.le)
    have hreg : e.symm (σ, z) ∈ Reg 𝐆 𝐗 P := by
      by_contra h
      have := (he.mem_sing_iff none_ne_twoPi (e.map_target ht)).1 h
      rw [e.right_inv ht] at this; exact hz this
    have h0 : (e' (e.symm (σ, z))).2 ≠ 0 := fun h => ((he'.mem_sing_iff ha hs).2 h) hreg
    obtain ⟨c, hc, hxc⟩ := mem_support.1 hreg
    obtain ⟨g, hg⟩ := eventually_vertical he hz ht hc hxc
    obtain ⟨k, hk⟩ := EGeZeroAddParam.exists_flat_eq he' hs h0 hc hxc
    have hcont : ContinuousAt (fun σ' : ℝ => e' (e.symm (σ', z))) σ :=
      (e'.continuousAt hs).comp (f := fun σ' : ℝ => e.symm (σ', z)) ((e.continuousAt_symm ht).comp (f := fun σ' : ℝ => ((σ', z) : ℝ × ℂ)) (by fun_prop))
    have hin : ∀ᶠ σ' in 𝓝 σ, e.symm (σ', z) ∈ e'.source :=
      ((e.continuousAt_symm ht).comp (f := fun σ' : ℝ => ((σ', z) : ℝ × ℂ)) (by fun_prop)).eventually (e'.open_source.mem_nhds hs)
    have key : ∀ᶠ σ' in 𝓝 σ, (e' (e.symm (σ', z))).1 = ((k⁻¹ * g) • btzPaperDev (σ', ‖z‖, 0)).1 := by
      filter_upwards [hcont.eventually hk, hg, hin] with σ' h1 h2 h3
      rw [e'.left_inv h3, h2] at h1
      rw [mul_smul, h1, inv_smul_smul]; rfl
    refine ⟨((k⁻¹ * g : 𝐆) : 𝐗 ≃ᵃ[ℝ] 𝐗).linear vertU |>.1, fst_linear_vertU_ne_zero _, key.mono fun σ' h => ?_⟩
    rw [h, key.self_of_nhds, smul_dev_vertical _ σ σ']; rfl

end NoLimit

/-! ## 3. The mixed diamonds of `M̄` (l.1104–1115) -/

section Mixed

open E0AbsMax.Mixed (exists_tendsto_of_monotone_gh isCompact_Jplus_inter_Jminus_singleton)

variable {P : Type u} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- The data of l.1104: `P` a spacetime with an open embedding `b : N → P` of a globally hyperbolic spacetime `N`, the BTZ points of `P` being the points out
of `b(N)`, and a chart `e` of `P` into `𝔼₀` whose target contains the spear of vertex `(v, 0, 0)` and radius `R`. -/
structure MixedData (D : Causal.Causality P) (n : Causal.Causality N) (b : N → P) (e : OpenPartialHomeomorph P (ℝ × ℂ)) (v R : ℝ) : Prop where
  target : IsSpacetime D
  source : IsSpacetime n
  gh : n.GloballyHyperbolic
  mor : IsAEMorphism 𝐆 𝐗 b
  emb : IsOpenEmbedding b
  compl : (range b)ᶜ = singType P 0
  chart : IsEChart none e
  pos : 0 < R
  spear : E0Spear.spear v R ⊆ e.target

namespace MixedData

variable {D : Causal.Causality P} {n : Causal.Causality N} {b : N → P} {e : OpenPartialHomeomorph P (ℝ × ℂ)} {v R : ℝ} (S : MixedData D n b e v R)
include S

/-- Two points of `N` are related in `P` only if they are in `N`: `b(N)` is causally convex. -/
theorem le_iff (y y' : N) : D.le ⊤ (b y) (b y') ↔ n.le ⊤ y y' := by
  have hP := singularFlatAxioms S.target
  let B : Opens P := ⟨range b, S.emb.isOpen_range⟩
  have hB : ∀ y y', D.le B (b y) (b y') ↔ n.le ⊤ y y' := fun y y' => (EGeZeroGluing.rel_range_iff S.source S.target S.mor S.emb.injective rfl y y').1
  have hGB : D.GloballyHyperbolicOn B := E0AbsMax.globallyHyperbolicOn_of_le_iff S.gh S.emb.continuous rfl hB
  have hconv := E0AbsMax.btzExt_causallyConvexIn_of_globallyHyperbolicOn hP S.compl.subset hGB
  rw [← hB]
  exact (Causal.Causality.le_iff_of_causallyConvexIn hP.causallyArcConnected hconv (show b y' ∈ B from ⟨y', rfl⟩) (show b y ∈ B from ⟨y, rfl⟩)).symm

/-- The points of `P` that are not BTZ points are in `b(N)`. -/
theorem mem_range_iff {x : P} : x ∈ range b ↔ x ∉ singType P 0 := by rw [← S.compl, mem_compl_iff, not_not]

/-- The points of the chart out of the axis are in `b(N)`. -/
theorem mem_range {x : E0} (hx : x ∈ e.target) (h0 : x.2 ≠ 0) : e.symm x ∈ range b := S.mem_range_iff.2 fun h => h0 (by
  haveI := S.target.isEManifold.locallyConnectedSpace
  have := (S.chart.mem_sing_iff none_ne_twoPi (e.map_target hx)).1 h.1
  rwa [e.right_inv hx] at this)

/-- The relation of `𝔼₀` between two points of the spear holds in `P`. -/
theorem le_of_le {x y : E0} (hx : x ∈ E0Spear.spear v R) (hy : y ∈ E0Spear.spear v R) (h : E0.causality.le ⊤ x y) : D.le ⊤ (e.symm x) (e.symm y) :=
  le_of_chart S.target S.chart (O := ⟨e.target, e.open_target⟩) subset_rfl (S.spear hx) (S.spear hy) (E0Spear.le_of_le_top_of_mem_spear S.spear hx hy h)

/-- « The spear can be chosen in such a way that `q ∉ 𝒮` » (l.1105). -/
theorem exists_radius {x : P} (hx : x ∉ singType P 0) : ∃ ρ, 0 < ρ ∧ ρ ≤ R ∧ x ∉ e.symm '' E0Spear.spear v ρ := by
  haveI := S.target.isEManifold.locallyConnectedSpace
  by_cases h : x ∈ e.symm '' E0Spear.spear v R
  · obtain ⟨w, hw, rfl⟩ := h
    have hwt := S.spear hw
    have h0 : w.2 ≠ 0 := fun h => hx ⟨(S.chart.mem_sing_iff none_ne_twoPi (e.map_target hwt)).2 (by rw [e.right_inv hwt]; exact h),
      hasType_of_isEChart S.chart (e.map_target hwt)⟩
    have hr : 0 < rad w := norm_pos_iff.2 h0
    have hR := hw.2
    refine ⟨rad w / 2, by linarith, by linarith, ?_⟩
    rintro ⟨y, hy, hye⟩
    have hyt := S.spear (E0Spear.spear_mono le_rfl (by linarith) hy)
    obtain rfl := e.symm.injOn hyt hwt hye
    linarith [hy.2]
  · exact ⟨R, S.pos, le_rfl, h⟩

/-- Below a point `q'` that is after a point `(t, 0, 0)` of the axis there are points `(t, w)` of the spear out of the axis. -/
theorem exists_offAxis_le {ρ : ℝ} (hρ0 : 0 < ρ) {t : ℝ} (ht : v ≤ t) {q' : P} (hlt : D.lt ⊤ (e.symm ((t, 0) : E0)) q') :
    ∃ w : ℂ, 0 < ‖w‖ ∧ ‖w‖ ≤ ρ ∧ D.le ⊤ (e.symm ((t, w) : E0)) q' := by
  have htO : ((t, 0) : E0) ∈ e.target := S.spear (E0Spear.axis_mem_spear S.pos.le ht)
  have hev : ∀ᶠ x in 𝓝 ((t, 0) : E0), e.symm x ∈ D.Iminus ⊤ {q'} :=
    (e.continuousAt_symm htO).eventually (D.isOpen_Iminus.mem_nhds (Causal.Precausality.mem_Iminus_singleton.2 hlt))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set w : ℂ := ((min (ε / 2) ρ : ℝ) : ℂ) with hw
  have hwn : ‖w‖ = min (ε / 2) ρ := by rw [hw, Complex.norm_real, Real.norm_of_nonneg (le_min (by linarith) hρ0.le)]
  refine ⟨w, by rw [hwn]; exact lt_min (by linarith) hρ0, by rw [hwn]; exact min_le_right _ _, ?_⟩
  have hd : dist ((t, w) : E0) (t, 0) < ε := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, hwn, max_eq_right (le_min (by linarith) hρ0.le)]
    linarith [min_le_left (ε / 2) ρ]
  exact D.le_of_lt (Causal.Precausality.mem_Iminus_singleton.1 (hball hd))

/-- **Points of the spear below one point of `N`, as high as one wants and at a distance `≥ r₀ > 0` of the axis, are impossible**: by compactness of the
circle a whole vertical null line would be below this point; it would converge in `N`, against `vertical_noLimit`. -/
theorem false_of_high {ρ : ℝ} (hρ : ρ ≤ R) {y' : N} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hseq : ∀ H : ℝ, ∃ w ∈ E0Spear.spear v ρ, r₀ ≤ rad w ∧ H ≤ w.1 ∧ D.le ⊤ (e.symm w) (b y')) : False := by
  haveI := S.source.t2
  haveI : Nonempty N := ⟨y'⟩
  have hT := (singularFlatAxioms S.source).tarentin
  choose w hw using fun k : ℕ => hseq k
  set A : Set ℂ := {w | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ} with hA
  have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => mem_closedBall_zero_iff.2 hw.2
  obtain ⟨z, hzA, ψ, hψ, hlim⟩ := hAc.tendsto_subseq (x := fun k => (w k).2) fun k => ⟨(hw k).2.1, (hw k).1.2⟩
  have hne : ∀ z ∈ A, z ≠ 0 := fun z hz h => by have := hz.1; rw [h, norm_zero] at this; linarith
  set σ₀ := v + ρ / 2 with hσ₀
  have hsp : ∀ σ, σ₀ ≤ σ → ∀ z ∈ A, ((σ, z) : E0) ∈ E0Spear.spear v R := fun σ hσ z hz =>
    ⟨by have := hz.2; simp only [fcoord, rad]; linarith, hz.2.trans hρ⟩
  -- the points of `N` read in the chart
  have hread : ∀ p : ℝ × ℂ, ∃ y : N, σ₀ ≤ p.1 → p.2 ∈ A → b y = e.symm p := fun p => by
    by_cases h : σ₀ ≤ p.1 ∧ p.2 ∈ A
    · obtain ⟨y, hy⟩ := S.mem_range (S.spear (hsp p.1 h.1 p.2 h.2)) (hne _ h.2)
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨y', fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose Y hY using hread
  have hbelow : ∀ σ, σ₀ ≤ σ → n.le ⊤ (Y (σ, z)) y' := by
    intro σ hσ
    have hcont : Tendsto (fun k => Y (σ, (w (ψ k)).2)) atTop (𝓝 (Y (σ, z))) := by
      rw [S.emb.isInducing.tendsto_nhds_iff, hY _ hσ hzA]
      refine Tendsto.congr (fun k => (hY (σ, (w (ψ k)).2) hσ ⟨(hw _).2.1, (hw _).1.2⟩).symm) ?_
      exact ((e.continuousAt_symm (S.spear (hsp σ hσ z hzA))).tendsto).comp (tendsto_const_nhds.prodMk_nhds hlim)
    have hev : ∀ᶠ k in atTop, Y (σ, (w (ψ k)).2) ∈ n.Jminus ⊤ {y'} := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge σ
      refine eventually_atTop.2 ⟨k₀, fun k hk => ?_⟩
      have h1 : (k₀ : ℝ) ≤ ψ k := by exact_mod_cast hk.trans (hψ.id_le k)
      have h2 := hw (ψ k)
      have h3 : σ ≤ (w (ψ k)).1 := hk₀.trans (h1.trans h2.2.2.1)
      have h4 : (w (ψ k)).2 ∈ A := ⟨h2.2.1, h2.1.2⟩
      refine Causal.Precausality.mem_Jminus_singleton.2 ((S.le_iff _ _).1 ?_)
      rw [hY (σ, (w (ψ k)).2) hσ h4]
      exact D.le_trans (S.le_of_le (hsp σ hσ _ h4) (E0Spear.spear_mono le_rfl hρ h2.1) (le_vertical_top h3)) h2.2.2.2
    exact Causal.Precausality.mem_Jminus_singleton.1 ((S.gh.isClosed_Jminus_singleton hT y').mem_of_tendsto hcont hev)
  have hmono : ∀ s t, σ₀ ≤ s → s ≤ t → n.le ⊤ (Y (s, z)) (Y (t, z)) := by
    intro s t hs hst
    refine (S.le_iff _ _).1 ?_
    rw [hY (s, z) hs hzA, hY (t, z) (hs.trans hst) hzA]
    exact S.le_of_le (hsp s hs z hzA) (hsp t (hs.trans hst) z hzA) (le_vertical_top hst)
  obtain ⟨y₁, hy₁⟩ := exists_tendsto_of_monotone_gh hT S.gh hmono (S.gh.2 (Y (σ₀, z)) y') fun t ht =>
    Causal.Causality.mem_diamond.2 ⟨hmono σ₀ t le_rfl ht, hbelow t ht⟩
  refine vertical_noLimit S.target.isEManifold S.chart (hne z hzA) (fun σ hσ => S.spear (hsp σ hσ z hzA)) (S.mem_range_iff.1 (mem_range_self y₁))
    (((S.emb.continuous.tendsto y₁).comp hy₁).congr' ?_)
  exact eventually_atTop.2 ⟨σ₀, fun σ hσ => hY (σ, z) hσ hzA⟩

/-- **The BTZ line of the vertex is not all below `q`**: what l.1108 uses when it takes for `K'`, a part of the shaft, a compact set. -/
theorem exists_bound_axis (q : P) : ∃ H : ℝ, ∀ t : ℝ, H ≤ t → ¬ D.le ⊤ (e.symm ((t, 0) : E0)) q := by
  have hP := singularFlatAxioms S.target
  by_contra hcon
  push Not at hcon
  obtain ⟨q', hqq', hq'0⟩ := E0AbsMax.exists_lt_notMem_sing hP q
  obtain ⟨y', rfl⟩ := S.mem_range_iff.2 hq'0
  obtain ⟨ρ, hρ0, hρ, hq'ρ⟩ := S.exists_radius hq'0
  have hstart : ∀ k : ℕ, ∃ a : E0, a ∈ E0Spear.spear v ρ ∧ 0 < rad a ∧ (k : ℝ) ≤ fcoord a ∧ D.le ⊤ (e.symm a) (b y') := by
    intro k
    obtain ⟨t, ht, htq⟩ := hcon (max (k : ℝ) v + ρ)
    have h1 := le_max_left (k : ℝ) v
    have h2 := le_max_right (k : ℝ) v
    obtain ⟨w, hw0, hwρ, hwle⟩ := S.exists_offAxis_le hρ0 (by linarith) (hP.pushUp.lt_of_le_of_lt htq hqq')
    exact ⟨(t, w), ⟨by simp only [fcoord, rad]; linarith, hwρ⟩, hw0, by simp only [fcoord, rad]; linarith, hwle⟩
  by_cases hall : ∀ k : ℕ, ∃ c ∈ E0Spear.spear v ρ, rad c = ρ ∧ (k : ℝ) ≤ c.1 ∧ D.le ⊤ (e.symm c) (b y')
  · refine S.false_of_high (y' := y') hρ hρ0 fun H => ?_
    obtain ⟨c, hc, h1, h2, h3⟩ := hall ⌈H⌉₊
    exact ⟨c, hc, h1.ge, (Nat.le_ceil H).trans h2, h3⟩
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    obtain ⟨a, ha, hra, hak, haq⟩ := hstart k
    refine S.false_of_high (y' := y') hρ hra fun H => ?_
    obtain ⟨c, hcQ, hwl, hac, hcq⟩ := exit S.target S.chart (T := max H a.1) ((E0Spear.spear_mono le_rfl hρ).trans S.spear) (a := a)
      ⟨ha, show a.1 ≤ max H a.1 from le_max_right _ _⟩ (fun ⟨x, hx, hxe⟩ => hq'ρ ⟨x, hx.1, hxe⟩) haq
    have hcal := E0.calculus_le hac
    rcases hwl with h1 | h1
    · have h2 : fcoord c ≤ c.1 := by simp only [fcoord, rad]; linarith [norm_nonneg c.2]
      exact absurd hcq (hk c hcQ.1 h1 (by linarith [hcal.2.2.2.2.1]))
    · exact ⟨c, hcQ.1, hcal.2.2.2.1, by rw [h1]; exact le_max_left _ _, hcq⟩

/-- **The mixed diamonds are compact** (l.1104–1115): `J(p, q)` for `p = (v, 0, 0)` a BTZ point and `q` not one. -/
theorem isCompact_diamond {q : P} (hq : q ∉ singType P 0) : IsCompact (D.diamond ⊤ (e.symm ((v, 0) : E0)) q) := by
  haveI := S.target.t2; haveI := S.source.t2; haveI := S.target.isEManifold.locallyConnectedSpace
  have hP := singularFlatAxioms S.target
  have hT := (singularFlatAxioms S.source).tarentin
  obtain ⟨yq, rfl⟩ := S.mem_range_iff.2 hq
  obtain ⟨ρ, hρ0, hρ, hqρ⟩ := S.exists_radius hq
  obtain ⟨H, hH⟩ := S.exists_bound_axis (b yq)
  set T := max H v + ρ + 1 with hTdef
  have hHm := le_max_left H v
  have hvm := le_max_right H v
  set Q := E0Spear.spear v ρ ∩ {x : E0 | x.1 ≤ T} with hQ
  have hQc : IsCompact Q := E0Spear.isCompact_spear_inter_le _ _ _
  have hspR : E0Spear.spear v ρ ⊆ E0Spear.spear v R := E0Spear.spear_mono le_rfl hρ
  have hsρ := hspR.trans S.spear
  have hQt : Q ⊆ e.target := inter_subset_left.trans hsρ
  have hqQ : b yq ∉ e.symm '' Q := fun ⟨x, hx, hxe⟩ => hqρ ⟨x, hx.1, hxe⟩
  -- no point of the lid is below `q`
  have hnolid : ∀ c ∈ E0Spear.spear v ρ, c.1 = T → ¬ D.le ⊤ (e.symm c) (b yq) := by
    intro c hc hcT hle
    have hax : ((fcoord c, 0) : E0) ∈ E0Spear.spear v R := E0Spear.axis_mem_spear S.pos.le hc.1
    have h1 : E0.causality.le ⊤ ((fcoord c, 0) : E0) c := by rw [E0.le_top_iff, E0.le_axis_iff rfl]
    refine hH (fcoord c) ?_ (D.le_trans (S.le_of_le hax (hspR hc) h1) hle)
    have := hc.2
    simp only [fcoord, rad] at this ⊢
    rw [hcT]; linarith
  -- the wall under the lid, and the compact set `K'` of its points below `q`, in `N`
  set W : Set E0 := Q ∩ {x | rad x = ρ} with hW
  have hrad : Continuous (rad : E0 → ℝ) := by unfold rad; fun_prop
  have hWc : IsCompact W := hQc.inter_right (isClosed_eq hrad continuous_const)
  have hWr : ∀ x ∈ W, e.symm x ∈ range b := fun x hx => S.mem_range (hQt hx.1) fun h => by
    have h1 : rad x = ρ := hx.2
    simp only [rad, h, norm_zero] at h1; linarith
  have hKW : IsCompact (b ⁻¹' (e.symm '' W)) := S.emb.isInducing.isCompact_preimage' (hWc.image_of_continuousOn (e.continuousOn_symm.mono (inter_subset_left.trans hQt)))
    (by rintro _ ⟨x, hx, rfl⟩; exact hWr x hx)
  set K : Set N := b ⁻¹' (e.symm '' W) ∩ n.Jminus ⊤ {yq} with hK
  have hKc : IsCompact K := hKW.inter_right (S.gh.isClosed_Jminus_singleton hT yq)
  set E : Set E0 := W ∩ e.symm ⁻¹' (b '' K) with hE
  have hEc : IsCompact E := hWc.of_isClosed_subset ((e.continuousOn_symm.mono (inter_subset_left.trans hQt)).preimage_isClosed_of_isClosed
    hWc.isClosed (hKc.image S.emb.continuous).isClosed) inter_subset_left
  have hmemK : ∀ c ∈ W, D.le ⊤ (e.symm c) (b yq) → ∃ y ∈ K, b y = e.symm c := by
    intro c hc hcq
    obtain ⟨y, hy⟩ := hWr c hc
    exact ⟨y, ⟨⟨c, hc, hy.symm⟩, Causal.Precausality.mem_Jminus_singleton.2 ((S.le_iff _ _).1 (hy ▸ hcq))⟩, hy⟩
  have hKq : ∀ y ∈ K, n.le ⊤ y yq := fun y hy => Causal.Precausality.mem_Jminus_singleton.1 hy.2
  set G := Q ∩ E0.causality.Jminus ⊤ E with hG
  have hGc : IsCompact G := hQc.inter_right (Causal.Causality.isClosed_Jminus_of_isCompact
    (Causal.Causality.isClosed_le E0.tarentin E0.isClosed_Jplus E0.isClosed_Jminus) hEc)
  have hvQ : ((v, 0) : E0) ∈ Q := ⟨E0Spear.axis_mem_spear hρ0.le le_rfl, show v ≤ T by linarith⟩
  have hvle : ∀ x ∈ E0Spear.spear v ρ, D.le ⊤ (e.symm ((v, 0) : E0)) (e.symm x) := fun x hx =>
    S.le_of_le (E0Spear.axis_mem_spear S.pos.le le_rfl) (hspR hx) (by rw [E0.le_top_iff, E0.le_axis_iff rfl]; exact hx.1)
  have hEq : D.diamond ⊤ (e.symm ((v, 0) : E0)) (b yq) = e.symm '' G ∪ b '' (n.Jplus ⊤ K ∩ n.Jminus ⊤ {yq}) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hpz, hzq⟩ := Causal.Causality.mem_diamond.1 hz
      by_cases hzQ : z ∈ e.symm '' Q
      · obtain ⟨x, hx, rfl⟩ := hzQ
        obtain ⟨c, hcQ, hwl, hxc, hcq⟩ := exit S.target S.chart hsρ hx hqQ hzq
        rcases hwl with h1 | h1
        · obtain ⟨y, hy, hyc⟩ := hmemK c ⟨hcQ, h1⟩ hcq
          exact Or.inl ⟨x, ⟨hx, c, ⟨⟨hcQ, h1⟩, y, hy, hyc⟩, hxc⟩, rfl⟩
        · exact absurd hcq (hnolid c hcQ.1 h1)
      · obtain ⟨c, hcQ, hwl, -, hcz⟩ := exit S.target S.chart hsρ hvQ hzQ hpz
        have hcq := D.le_trans hcz hzq
        rcases hwl with h1 | h1
        · obtain ⟨y, hy, hyc⟩ := hmemK c ⟨hcQ, h1⟩ hcq
          rw [← hyc] at hcz
          obtain ⟨x, rfl⟩ : z ∈ range b := S.mem_range_iff.2 fun hz0 => S.mem_range_iff.1 (mem_range_self y) (hP.mem_sing_zero_of_le hz0 hcz)
          exact Or.inr ⟨x, ⟨⟨y, hy, (S.le_iff _ _).1 hcz⟩, Causal.Precausality.mem_Jminus_singleton.2 ((S.le_iff _ _).1 hzq)⟩, rfl⟩
        · exact absurd hcq (hnolid c hcQ.1 h1)
    · rintro (⟨x, ⟨hxQ, c, ⟨hcW, y, hy, hyc⟩, hxc⟩, rfl⟩ | ⟨x, ⟨⟨y, hy, hyx⟩, hxq⟩, rfl⟩)
      · refine Causal.Causality.mem_diamond.2 ⟨hvle x hxQ.1, D.le_trans (S.le_of_le (hspR hxQ.1) (hspR hcW.1.1) hxc) ?_⟩
        rw [← hyc]; exact (S.le_iff _ _).2 (hKq y hy)
      · obtain ⟨c, hcW, hc⟩ := hy.1
        refine Causal.Causality.mem_diamond.2 ⟨?_, (S.le_iff _ _).2 (Causal.Precausality.mem_Jminus_singleton.1 hxq)⟩
        exact D.le_trans (hc ▸ hvle c hcW.1.1) ((S.le_iff _ _).2 hyx)
  rw [hEq]
  exact (hGc.image_of_continuousOn (e.continuousOn_symm.mono (inter_subset_left.trans hQt))).union
    ((isCompact_Jplus_inter_Jminus_singleton hT S.gh hKc yq).image S.emb.continuous)

end MixedData

end Mixed

/-! ## 4. The push-out `M̄` of `M` and `N` (l.1095–1115) -/

section Pushout

/-- An `𝔼_{A ∖ {0}}`-manifold has no BTZ point. -/
theorem singType_zero_eq_empty {N : Type v} [TopologicalSpace N] [LocallyConnectedSpace N] [SingularGXStructure 𝐆 𝐗 N] {A : Set ℝ} (hN : BTZType.IsEManifold N (A \ {0})) :
    singType N 0 = ∅ := eq_empty_of_forall_notMem fun x hx => by
  obtain ⟨β, hβ, h⟩ := hN x hx.1
  exact hβ.2 (h.unique hx.1 hx.2)

/-- **The push-out `M̄` of l.1095**, `M` not asked Cauchy-compact: `M` a globally hyperbolic `𝔼_A`-manifold, Cauchy-maximal, `N` a globally hyperbolic
`𝔼_{A*}`-manifold, `j : reg_{>0}(M) → N` an embedding that is an a.e. morphism. `M̄` is an `𝔼_A`-manifold and is globally hyperbolic; `M → M̄` is an open
embedding, `N → M̄` a BTZ-extension, they agree on `reg_{>0}(M)`, and they cover `M̄`. -/
theorem exists_pushout {A : Set ℝ} {M : EGeZeroMfd.{0}} {N : EGeZeroMfd.{w}} (hM : BTZType.IsEManifold M A) (hN : BTZType.IsEManifold N (A \ {0}))
    {C : Causal.Causality M} (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) {n : Causal.Causality N}
    (hn : IsSpacetime n) (hGN : n.GloballyHyperbolic) {j : M.opens (regPos M) → N} (hj : IsEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j) :
    ∃ (P : EGeZeroMfd.{w}) (D : Causal.Causality P) (a : M → P) (b : N → P), IsSpacetime D ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold P A ∧
      IsOpenEmbedding a ∧ IsAEMorphism 𝐆 𝐗 a ∧ EGeZeroExtensions.IsBTZEmbedding b ∧ (∀ x : M.opens (regPos M), a (x : M) = b (j x)) ∧
      range a ∪ range b = univ ∧ ∀ x y, a x = b y → ∃ z : M.opens (regPos M), (z : M) = x ∧ j z = y := by
  have hN0 := singType_zero_eq_empty hN
  have hM0 : singType (M.opens (regPos M)) 0 = ∅ := eq_empty_of_forall_notMem fun x hx =>
    x.2 ((mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val (regPos M)) (regPos M).isOpen.isOpenEmbedding_subtypeVal).2 hx)
  have hi : EGeZeroExtensions.IsBTZEmbedding (Subtype.val : M.opens (regPos M) → M) := isBTZEmbedding_regPos
  obtain ⟨P, e, ⟨h1, h2⟩, h3⟩ := EGeZeroGluing.exists_glued (M₀ := M.opens (regPos M)) hi hj hja hn hGN (by rw [hN0, hM0, image_empty])
  obtain ⟨D, hD, -⟩ := P.existsUnique_isSpacetime
  have hcov : ∀ p, p ∈ range (e ∘ Gluing.ι₁ (Subtype.val : M.opens (regPos M) → M) j) ∨ p ∈ range (e ∘ Gluing.ι₂ (Subtype.val : M.opens (regPos M) → M) j) :=
    fun p => by
      rcases Gluing.exists_ι (e.symm p) with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact .inl ⟨x, by simp [hx]⟩
      · exact .inr ⟨x, by simp [hx]⟩
  have hbc : (range (e ∘ Gluing.ι₂ (Subtype.val : M.opens (regPos M) → M) j))ᶜ = singType P 0 := by
    refine h3.3.antisymm fun p hp => ?_
    rintro ⟨y, rfl⟩
    have := (mem_singType_iff_of_isOpenEmbedding h3.2 h3.isOpenEmbedding).1 hp
    rw [hN0] at this; exact this.elim
  have hs : singType P 0 ⊆ range (e ∘ Gluing.ι₁ (Subtype.val : M.opens (regPos M) → M) j) := fun p hp =>
    (hcov p).resolve_right (hbc ▸ hp : p ∈ (range (e ∘ Gluing.ι₂ (Subtype.val : M.opens (regPos M) → M) j))ᶜ)
  -- the mixed diamonds
  have hmix : ∀ p ∈ singType P 0, ∀ q ∉ singType P 0, IsCompact (D.diamond ⊤ p q) := by
    intro p hp q hq
    obtain ⟨m, rfl⟩ := hs hp
    have hm : m ∈ singType M 0 := (mem_singType_iff_of_isOpenEmbedding h2 h1).1 hp
    obtain ⟨v, R, hR, W, f, hW, hfa, hfo, hfv⟩ := EGeZeroTube.exists_spear_chart hC hG hmax hm
    have hvW := hW (vertex_mem_spear hR.le le_rfl)
    obtain ⟨c, hc, -, hct, hcf⟩ := exists_chart_of_map (h2.comp hfa) (h1.comp hfo) ⟨_, hvW⟩
    have h4 := (hcf ⟨_, hvW⟩).2
    rw [co_vertex, comp_apply, hfv] at h4
    rw [← h4]
    refine MixedData.isCompact_diamond ⟨hD, hn, hGN, h3.2, h3.isOpenEmbedding, hbc, hc, hR, fun x hx => ?_⟩ hq
    rw [hct]; exact hW (show co (co.symm x) ∈ _ by rwa [co.apply_symm_apply])
  have hgh : ∀ {Q : EGeZeroMfd.{0}} {q : Causal.Causality Q} (_ : IsSpacetime q) {k : Q → P} (_ : IsAEMorphism 𝐆 𝐗 k) (ho : IsOpenEmbedding k),
      q.GloballyHyperbolic → D.GloballyHyperbolicOn ⟨range k, ho.isOpen_range⟩ := fun hq _ hka ho hqG =>
    E0AbsMax.globallyHyperbolicOn_of_le_iff hqG ho.continuous rfl fun x y => (EGeZeroGluing.rel_range_iff hq hD hka ho.injective rfl x y).1
  have hGb : D.GloballyHyperbolicOn ⟨_, h3.isOpenEmbedding.isOpen_range⟩ := E0AbsMax.globallyHyperbolicOn_of_le_iff hGN h3.continuous rfl fun x y =>
    (EGeZeroGluing.rel_range_iff hn hD h3.2 h3.injective rfl x y).1
  refine ⟨P, D, _, _, hD, E0AbsMax.globallyHyperbolic_of_twoOpens (singularFlatAxioms hD) hs h3.3 (hgh hC h2 h1 hG) hGb hmix, fun p hp => ?_, h1, h2, h3,
    fun x => congrArg e (Gluing.ι₁_j₁ x), eq_univ_of_forall hcov, fun x y h => ?_⟩
  · rcases hcov p with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨β, hβ, h⟩ := hM x ((h2.preimage_reg_sing h1.isLocalHomeomorph).2.le hp)
      exact ⟨β, hβ, (hasType_iff_of_isOpenEmbedding h2 h1).2 h⟩
    · obtain ⟨β, hβ, h⟩ := hN x ((h3.2.preimage_reg_sing h3.isOpenEmbedding.isLocalHomeomorph).2.le hp)
      exact ⟨β, hβ.1, (hasType_iff_of_isOpenEmbedding h3.2 h3.isOpenEmbedding).2 h⟩
  · obtain ⟨z, h5, h6⟩ := (Gluing.ι₁_eq_ι₂_iff hi.isEmbedding.injective hj.injective).1 (e.injective h)
    exact ⟨z, h5, h6⟩

end Pushout

/-! ## 5. The proposition -/

section Main

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {A : Set ℝ}

/-- `reg_{>0}(M)` is an `𝔼_{A*}`-manifold, `A* = A ∖ {0}`. -/
theorem isEManifold_reg (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    BTZType.IsEManifold O (A \ {0}) := by
  haveI := hC.isEManifold.locallyConnectedSpace
  intro x hx
  obtain ⟨α, hα, h⟩ := isEManifold_opens hM O x hx
  refine ⟨α, ⟨hα, ?_⟩, h⟩
  rintro rfl
  have h1 : (x : M) ∈ singType M 0 := (mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal).2 ⟨hx, h⟩
  have h2 : (x : M) ∈ (O : Set M) := x.2
  rw [hO, regType_pos_eq hC.isEManifold] at h2
  exact h2 h1

/-- **`reg_{>0}(M)` is `𝔼_{A*}`-maximal** (l.1095–1115), `M` connected or not, a compact Cauchy surface being enough, smooth or not. -/
theorem isEAMaximalOver_reg (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (hc : EGeZeroAbsMax.IsCauchyCompact C)
    (hmax : E0Class.IsCauchyMaximal C A) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    EGeZeroAbsMax.IsEAMaximalOver.{0, w} O (A \ {0}) := by
  intro N _ _ n φ hn hGN hN hm hφ hφe
  have hOs := (btzrem_reg_GH hC hG hO).2.1
  refine EGeZeroAbsMax.isIsom_of_surjective hOs hn hφ hφe.injective fun y => ?_
  have hmax' : E0Class.IsCauchyMaximal C {α | 0 ≤ α} :=
    (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hC.isEManifold).2 ((EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hM).1 hmax)
  let M' : EGeZeroMfd.{0} := .ofSpacetime hC
  let N' : EGeZeroMfd.{w} := .ofSpacetime hn
  obtain rfl : O = regPos M' := SetLike.coe_injective (hO.trans (regType_pos_eq hC.isEManifold))
  obtain ⟨P, D, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_pushout (M := M') (N := N') hM hN hC hG hmax' hn hGN hφe hφ
  -- each component of `M̄` meets `M`
  have hmeet : ∀ p : P, (connectedComponent p ∩ range a).Nonempty := by
    intro p
    rcases (h8.symm ▸ mem_univ p : p ∈ range a ∪ range b) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨_, mem_connectedComponent, x, rfl⟩
    · obtain ⟨_, hx, z, rfl⟩ := hm x
      exact ⟨b (φ z), h6.continuous.image_connectedComponent_subset x ⟨_, hx, rfl⟩, z, h7 z⟩
  obtain ⟨x, hx⟩ := (EGeZeroAbsMax.isEAMaximalOver_of_isCauchyMaximal hC hM hG hc hmax P D a h1 h2 h3 hmeet h5 h4.isEmbedding).surjective (b y)
  obtain ⟨z, -, hz⟩ := h9 x y hx
  exact ⟨z, hz⟩

/-- `reg_{>0}(M)` is connected if `M` is. -/
theorem connectedSpace_reg [ConnectedSpace M] (hC : IsSpacetime C) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) : ConnectedSpace O := by
  obtain rfl : O = regPos (.ofSpacetime hC : EGeZeroMfd.{0}) := SetLike.coe_injective (hO.trans (regType_pos_eq hC.isEManifold))
  let M' : EGeZeroMfd.{0} := .ofSpacetime hC
  exact (EGeZeroExtensions.IsBTZEmbedding.connectedSpace_iff (M := M'.opens (regPos M')) (N := M') isBTZEmbedding_regPos).1 ‹ConnectedSpace M›

/-- The same with the targets connected, l.1056, for `M` not empty. -/
theorem isEAMaximal_reg [Nonempty M] (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (hc : EGeZeroAbsMax.IsCauchyCompact C)
    (hmax : E0Class.IsCauchyMaximal C A) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) : EGeZeroAbsMax.IsEAMaximal.{0, w} O (A \ {0}) := by
  intro N _ _ n φ hn hGN hN hNc hφ hφe
  refine isEAMaximalOver_reg hC hM hG hc hmax hO N n φ hn hGN hN (fun y => ?_) hφ hφe
  obtain ⟨x⟩ : Nonempty O := by
    haveI := hC.isEManifold.locallyConnectedSpace
    obtain ⟨x, hx⟩ := (isPortly_reg 𝐆 𝐗 M).dense.nonempty
    refine ⟨x, ?_⟩
    rw [← SetLike.mem_coe, hO, regType_pos_eq hC.isEManifold]
    exact fun h => h.1 hx
  exact ⟨φ x, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, x, rfl⟩

/-- **With l.1044 as printed the maximality is false** for every `M` of l.1078, so `btzprop:abs_max` is false as printed: `reg_{>0}(M) → reg_{>0}(M) ⊔ 𝕄` is an embedding that is not onto. -/
theorem false_of_letter (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) {O : Opens M}
    (hO : (O : Set M) = regType M {β | 0 < β}) (h : EGeZeroAbsMax.IsEAMaximalLetter.{0, 0} O (A \ {0})) : False :=
  EGeZeroAbsMax.false_of_isEAMaximalLetter (btzrem_reg_GH hC hG hO).2.1 (isEManifold_reg hC hM hO) (btzrem_reg_GH hC hG hO).1 h

/-- `btzprop:abs_max` (`BTZ_1.tex:1078–1082`), for every set `A` of angles and every `𝔼_A`-manifold `M`, massive lines included, connected or not, globally hyperbolic,
Cauchy-compact and Cauchy-maximal. `O = reg_{>0}(M)`, with its own causality, is an `𝔼_{A*}`-manifold; it is globally hyperbolic; it is `𝔼_{A*}`-maximal, for the
targets `N` with each component met by it, and for `M` connected it is connected and `𝔼_{A*}`-maximal among the connected targets; it is Cauchy-complete. Last clause:
each smooth space-like compact Cauchy surface `Σ` of `M` gives a complete `Σ*`, which has the massive points of `Σ` and is `Σ` near each of them. -/
theorem btzprop_abs_max (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (hc : SmoothCauchy.IsSmoothCauchyCompact C)
    (hmax : E0Class.IsCauchyMaximal C A) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    (IsSpacetime (openCausality C O) ∧ BTZType.IsEManifold O (A \ {0})) ∧
    (openCausality C O).GloballyHyperbolic ∧
    (EGeZeroAbsMax.IsEAMaximalOver.{0, w} O (A \ {0}) ∧ (ConnectedSpace M → ConnectedSpace O ∧ EGeZeroAbsMax.IsEAMaximal.{0, w} O (A \ {0}))) ∧
    SmoothCauchy.IsSmoothCauchyComplete (openCausality C O) ∧
    ∀ S : Set M, CuspCauchy.IsSmoothCauchySurface C S → EGeZeroAddParam.IsSurface ∞ S → IsCompact S →
      ∃ S' : Set O, CuspCauchy.IsSmoothCauchySurface (openCausality C O) S' ∧ EGeZeroAddParam.IsSurface ∞ S' ∧ CuspCauchy.IsMetricallyComplete S' ∧
        ∀ y : O, (y : M) ∈ Sing 𝐆 𝐗 M → (y ∈ S' ↔ (y : M) ∈ S) ∧ (y ∈ S' → ∀ᶠ z : O in 𝓝 y, z ∈ S' ↔ (z : M) ∈ S) := by
  have hmax' : E0Class.IsCauchyMaximal C {α | 0 ≤ α} :=
    (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hC.isEManifold).2 ((EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hM).1 hmax)
  obtain ⟨h1, h2, -, -⟩ := btzrem_reg_GH hC hG hO
  have hc' : EGeZeroAbsMax.IsCauchyCompact C := by obtain ⟨S, hS, -, hSc⟩ := hc; exact ⟨S, hS.cauchy, hSc⟩
  refine ⟨⟨h2, isEManifold_reg hC hM hO⟩, h1, ⟨isEAMaximalOver_reg hC hM hG hc' hmax hO, fun _ => ⟨connectedSpace_reg hC hO, isEAMaximal_reg hC hM hG hc' hmax hO⟩⟩,
    EGeZeroSpearFamily.isSmoothCauchyComplete_reg_of_compact hC hG hmax' hc hO, fun S hS hS' hSc => ?_⟩
  obtain ⟨S', h3, h4, h5, h6⟩ := EGeZeroSpearFamily.exists_star hC hG hmax' hS (Or.inr hSc) hO
  exact ⟨S', h3, h6 hS', h4, h5⟩

end Main

/-! ## 6. Instances -/

section Instance

/-- A set which, read in an a.e. chart into a model `𝔼_a`, `a ≠ 2π`, is `{t = 0}`: a smooth surface at each point of the chart, space-like at the regular ones. -/
theorem slice_of_isAEChart {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {a : AIdx} (ha : a ≠ twoPi) {c : OpenPartialHomeomorph M (EAll a)}
    (hc : Causal.IsAEChart 𝐆 𝐗 c) {S : Set M} (hS : ∀ y ∈ c.source, (y ∈ S ↔ (eCoord a (c y)).1 = 0)) {x : M} (hx : x ∈ c.source) :
    EGeZeroAddParam.IsSurfaceAt ∞ S x ∧ (x ∈ Reg 𝐆 𝐗 M → CuspCauchy.IsSpacelikeAt ⊤ S x) := by
  have he := CuspCauchy.isEChart_of_isAEChart hc
  have hF : ∀ p : ℝ × ℂ, HasFDerivAt (Prod.fst : ℝ × ℂ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := fun p => hasFDerivAt_fst
  have hev : ∀ᶠ y in 𝓝 x, (y ∈ S ↔ (c.transHomeomorph (eCoord a) y).1 = 0) := by
    filter_upwards [c.open_source.mem_nhds hx] with y hy using hS y hy
  refine ⟨⟨a, _, he, hx, Prod.fst, contDiffAt_fst, ?_, hev⟩, fun hr => ?_⟩
  · rw [(hF _).fderiv]
    intro h; have := congrArg (fun T : (ℝ × ℂ) →L[ℝ] ℝ => T (1, 0)) h; simp at this
  · have h0 : (c.transHomeomorph (eCoord a) x).2 ≠ 0 := fun h => (he.mem_sing_iff ha hx).2 h hr
    exact CuspCauchy.isSpacelikeAt_of_chart le_top he hx hr h0 contDiffAt_fst (fun v hv h6 => by
      rw [(hF _).fderiv] at h6; exact EGeZeroAddParam.ds2_pos_of_fst_eq_zero a h0 hv h6) hev

open EGeZeroAbsMax.Pillow in
attribute [local instance] str Causal.EAlphaGX.singularGX fact_pi in
/-- **An instance of all the hypotheses of `btzprop_abs_max`**, `0 ∈ A`: the maximal Cauchy extension of `ℝ × P`, `P` the flat sphere with four cone points of angle `π`,
and the image of `{0} × P`. It has massive points; it has no BTZ point, which the proof shows (`hMA`) and the statement does not say. -/
theorem exists_instance : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), ConnectedSpace M ∧ IsSpacetime C ∧
    C.GloballyHyperbolic ∧ BTZType.IsEManifold M {0, π} ∧ SmoothCauchy.IsSmoothCauchyCompact C ∧ E0Class.IsCauchyMaximal C {0, π} ∧ (singType M π).Nonempty := by
  obtain ⟨M, _, s, C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} isMassManifold globallyHyperbolic
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s
  letI : SingularGXStructure 𝐆 𝐗 Sp := (strEquiv 𝐆 𝐗 Sp).symm str
  haveI : ConnectedSpace Pil := q_surjective.connectedSpace continuous_q
  haveI : CompactSpace Pil := Quotient.compactSpace
  have hD : IsSpacetime caus := isSpacetime_iff_isMassManifold.2 isMassManifold
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : E0Class.IsCauchyEmb caus C φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hD hC).2 h2
  have hφo := hφ.isOpenEmbedding
  have hMA : BTZType.IsEManifold M {π} := hφ.isEManifold hC (isEManifold_iff.2 massCovered_pi)
  have hMA' : BTZType.IsEManifold M {0, π} := fun x hx => (hMA x hx).imp fun _ h => ⟨Or.inr h.1, h.2⟩
  let S : Set M := φ '' {p : Sp | p.1 = 0}
  -- near each point of `M` that comes from `ℝ × P`, a chart in which `S` is `{t = 0}`
  let a : AIdx := some ⟨π, Real.pi_pos⟩
  have ha : a ≠ twoPi := fun h => by
    have := congrArg Subtype.val (Option.some_injective _ h)
    simp only at this; linarith [Real.pi_pos]
  have hloc : ∀ p : Sp, EGeZeroAddParam.IsSurfaceAt ∞ S (φ p) ∧ (φ p ∈ Reg 𝐆 𝐗 M → CuspCauchy.IsSpacelikeAt ⊤ S (φ p)) := by
    intro p
    obtain ⟨i, x, rfl⟩ := exists_emb p
    haveI : Nonempty tube := ⟨x⟩
    haveI := hD.isEManifold.locallyConnectedSpace
    haveI : LocallyConnectedSpace tube := (isOpenEmbedding_emb i).locallyConnectedSpace
    have hk : IsOpenEmbedding (φ ∘ emb i) := hφo.comp (isOpenEmbedding_emb i)
    have hka : Causal.IsAEMorphism 𝐆 𝐗 (φ ∘ emb i) :=
      Causal.IsAEMorphismOf.comp (isAEMorphism_iff_causal.1 hφ.isAEMorphism) (Causal.SingularRigid.isMorOn_top_iff.1 (isMorOn_emb i)).1
    have ho := tube.isOpen.isOpenEmbedding_subtypeVal
    have e1 := Causal.isAEChart_of_isAEMorphism_of_isLocalHomeomorph hka hk.isLocalHomeomorph (e := hk.toOpenPartialHomeomorph _) rfl
    have e2 := Causal.isAEChart_of_isAEMorphism_of_isLocalHomeomorph (Causal.isAEMorphism_opensSingular_val (G := 𝐆) (X := 𝐗) tube) ho.isLocalHomeomorph
      (e := ho.toOpenPartialHomeomorph _) rfl
    have e3 := (e1.symm.trans e2).trans (isAEChart_modelIso a).symm
    have hval : ∀ y : tube, (((hk.toOpenPartialHomeomorph _).symm.trans (ho.toOpenPartialHomeomorph _)).trans
        (modelIso a).toOpenPartialHomeomorph.symm) (φ (emb i y)) = (modelIso a).symm (y : Causal.Massive π) := fun y => by
      show (modelIso a).symm (((hk.toOpenPartialHomeomorph (φ ∘ emb i)).symm ((φ ∘ emb i) y) : tube) : Causal.Massive π) = _
      rw [hk.toOpenPartialHomeomorph_left_inv]
    have hsrc : ∀ q, q ∈ (((hk.toOpenPartialHomeomorph _).symm.trans (ho.toOpenPartialHomeomorph _)).trans
        (modelIso a).toOpenPartialHomeomorph.symm).source ↔ q ∈ range (φ ∘ emb i) := fun q => by simp
    have hfst : ∀ y : EAll a, (modelIso a y).1 = (eCoord a y).1 := fun y => by
      obtain ⟨y, rfl⟩ := Quotient.mk''_surjective (s₁ := MulAction.orbitRel (GammaA π) (DInfty × ℝ)) y
      rfl
    refine slice_of_isAEChart ha e3 (fun q hq => ?_) ((hsrc _).2 ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (hsrc q).1 hq
    rw [comp_apply, hval, ← hfst, Homeomorph.apply_symm_apply]
    exact hφo.injective.mem_set_image
  obtain ⟨x, hx⟩ : ∃ x : Sp, x ∈ singType Sp π := ⟨(0, q (cen (false, false))), by rw [singType_eq_sing]; exact (mem_sing_iff _).2 ⟨_, rfl⟩⟩
  refine ⟨M, _, inferInstance, C, hφ.connectedSpace hC, hC, hφ.globallyHyperbolic_target, hMA', ⟨S, ⟨EGeZeroTube.image_cauchy hD hC hφ (isCauchySurface_slice 0), ?_⟩,
    ?_, (isCompact_slice 0).image hφo.continuous⟩, (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hMA').2 h3, ⟨_, mem_singType_image hφ.isAEMorphism hφo hx⟩⟩
  · rintro _ ⟨p, -, rfl⟩ hr; exact (hloc p).2 hr
  · rintro _ ⟨p, -, rfl⟩; exact (hloc p).1

/-- **An instance of all the hypotheses of `exists_pushout`, with a massive line and a BTZ line in a connected `M`**, for `N = reg_{>0}(M)` and the identity. -/
theorem exists_instance_pushout : ∃ (M : EGeZeroMfd.{0}) (C : Causal.Causality M) (N : EGeZeroMfd.{0}) (n : Causal.Causality N) (j : M.opens (regPos M) → N),
    ConnectedSpace M ∧ IsSpacetime C ∧ C.GloballyHyperbolic ∧ E0Class.IsCauchyMaximal C {α | 0 ≤ α} ∧ (∃ κ : ℝ, 0 < κ ∧ κ ≠ 2 * π ∧ (singType M κ).Nonempty) ∧
      (singType M 0).Nonempty ∧ IsSpacetime n ∧ n.GloballyHyperbolic ∧ BTZType.IsEManifold N ({α | 0 ≤ α} \ {0}) ∧ IsEmbedding j ∧ IsAEMorphism 𝐆 𝐗 j := by
  obtain ⟨M, _, _, C, h1, hC, hG, hmax, hκ, Δ, p, -, -, hΔ, hp, -⟩ := EGeZeroTube.exists_instance
  let M' : EGeZeroMfd.{0} := .ofSpacetime hC
  have hO : ((regPos M' : Opens M) : Set M) = regType M {β | 0 < β} := (regType_pos_eq hC.isEManifold).symm
  obtain ⟨h2, h3, -, -⟩ := btzrem_reg_GH hC hG hO
  exact ⟨M', C, M'.opens (regPos M'), _, id, h1, hC, hG, hmax, hκ, ⟨p, hΔ.subset hC.isEManifold hp⟩, h3, h2,
    isEManifold_reg hC hC.isEManifold hO, .id, isAEMorphism_id⟩

end Instance

end EGeZeroRegMax
end GX
