import GX.BBS.HSIsotropicApexChart

/-!
# The time orientation of the apex chart at a degree-`2` space-like apex: a lift of the first factor increasing along every future `ε`-arc, across the seam and through `p̄`

Research target `T-bbs-ds-apex-chart-orientation` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N54 § 1), item (iii) of `T-bbs-ds-isotropic-spacelike` completed, BBS § 5.2,
`papers/bbs/legacy/labeled/colI_v1.tex` l.2025–2028. No ledger label of its own: pseudo-label
`BBS:l2027:apex-chart-orientation`, **not marked** (the master records research results). 0 `sorry`.
The time orientation of record is `DSLe` read in charts along a leaf (DEC-280 (b)); the lift `Θ`
is a definitional device (DEC-213).

> Future oriented isotropic directions defines two oriented line fields on the regular part of
> $T$, defining two oriented foliations. Since we assume that $\Sigma$ is causal, space-like
> singularities have degree $2$, and these foliations extend continuously on sigularities (but
> not differentially) as regular oriented foliations. (l.2025–2028)

## Main declarations

Throughout `C : GammaLinkCircle L`, `p = C.pt ∈ dS²`, `Δ : C.DevData`, `ε² = 1`,
`Φ = Δ.apexLabelPair ε hε s₀ s₁ δ` (`GX.GammaLinkCircle.DevData.apexLabelPair`), `Φ₁` its first
factor (the `ε`-label read over the period from the seam `s₀`).

* **The theorem.** **`GX.GammaLinkCircle.DevData.ApexChartData.apexOrientation`**: for every open
  `U ∋ p̄` in the tube `{ht < δ}` (the `U` of `ApexChartData.exists_isOpenEmbedding` is one,
  `…ApexChartData.exists_isOpenEmbedding_orientation`), an open `U′`, `p̄ ∈ U′ ⊆ U`, and
  `Θ : 𝔢(L) → ℝ` continuous on `U′` with `bdAngle ∘ Θ = Φ₁` on `U′`, such that **(2)** along every
  future `ε`-arc in `U′` (the data of `IsoFutArc`) `ε Θ` is monotone, strictly larger at the end
  when the ends differ; **(3)** along every chain of such arcs `ε Θ x ≤ ε Θ y`, strictly when
  `x ≠ y`; **(4)** `ε Θ [σ₋, t] < ε Θ p̄ < ε Θ [σ₊, t′]` for `0 < t, t′ < t₀`.
* **(1) The lift.** `GX.exists_bdAngle_lift` (a local section of the covering `bdAngle`,
  `GX.RP1.isLocalHomeomorph_proj`).
* **(2) The seam crossing, chart-free.** `GX.monotoneOn_of_branches` with
  `GX.eventually_branch_sub`: a continuous function lying near each point on one of two strictly
  increasing branches mod `ℤ` follows the branch through the point. Applied by
  `…IsApexRadius.lift_monotoneOn` (along `[σ + s(t) n]`, `s` monotone) with the branches
  `ε F_A ∘ G`, `ε F_{ρA} ∘ G` (`GX.exists_continuous_strictMono_bdAngle_smul`,
  `GX.exists_continuous_bdAngle_isoCurve`, `GX.strictMono_mul_comp`); `…lift_monotoneOn_isoFutArc`,
  `…lift_le_of_isoFutArcIn`. No case analysis on the side of the seam.
* **(3) Chains.** `GX.SingularHSStructure.IsoFutArcIn` (a future arc inside a set);
  `…IsApexRadius.lift_le_of_transGen`.
* **(4) Through `p̄`.** `…mk_eq_isoCurve_of_isoL` (the radial segment over an isotropic point is
  `[p + S(t) n]`), `…IsApexRadius.lift_radial`, `…lift_radial_apex`, `…IsApexRadius.lift_apex`.
* **Instances.** `GX.SingularHSStructure.exists_isoFutArcIn_through` (a future arc through every
  regular de Sitter point of an open set), `…IsApexRadius.mk_mem_regDeSitter`,
  `…ApexChartData.exists_seam_crossing` (an arc through a point `[E s₀, t₁]` of the seam, distinct
  ends, `ε Θ` rising strictly through it), `GX.apexOrientation_of_fibres`,
  **`GX.apexOrientation_instance`** (at `isoBasePt`, positive and negative space-like `L` of degree
  `2`, every `Δ`, both `ε`: `σ₊ ≠ σ₋`, the seam crossing and (4)).

## Hypothesis checklist

| roadmap block / N54 § 1 | here |
|---|---|
| `C.linkType.degree = 2`, `h : Δ.ApexChartData ε hε s₀ s₁ δ` | ⚠ weakened: (1)–(4) use only `h.r₀ : Δ.IsApexRadius ε hε s₀ δ` (`lift_*`); degree `2` only for the chart `U` and the instance |
| `U` the neighbourhood of `exists_isOpenEmbedding` | ⚠ weakened: any open `U ∋ p̄` in the tube |
| (1) `U′ ⊆ U`, `ContinuousOn Θ U′`, `bdAngle (Θ x) = (Φ x).1` | ✓; also `bdAngle (Θ p̄) = ι_ε p` |
| (2) arcs given by the data of `IsoFutArc` with `c '' [a, b] ⊆ U′` | ✓ (`MapsTo c (Icc a b) U′`); monotone, strict when `c a ≠ c b` |
| (3) `TransGen` of such arcs | ✓ `≤`, and `<` when `x ≠ y` (stronger) |
| (4) `σ₊ ∈ C.chartFiber (dirOf p (isoDir ε p))`, `σ₋ ∈ … (−isoDir ε p)` | ✓ for every such pair, no degree hypothesis |
| instance: degree-`2` instance, both `ε`, a seam crossing and (4) | ✓ `apexOrientation_instance` (both signs of `L`) |

## SCOPE (disclosed)

* **(0) Readings.** « Oriented through `p̄` » (l.2028) is read as the strict inequalities of item (4)
  for one lift `Θ` (DEC-213), not as a single future causal curve through `p̄`, which lies in no chart
  of the suspension structure; the chains of item (3) are chains of arcs each inside `U′`
  (`IsoFutArcIn`), not `IsoFutLeafRel`.
* **(a) What is ordered.** `Θ` orders the `ε`-leaves inside `U′` only; it is one lift of the first
  factor of the chart (two lifts differ by an integer-valued function, not studied here). The global orientation of
  the foliation of a singular HS-surface is HSIsotropicOrient's (`IsoFutLeafRel`).
* **(b) Not here.** « not differentially » (l.2028); the `(−ε)`-leaves and the second factor (in
  `GX.BBS.HSApexFlowBox` the two lifts are, up to a sign and a common factor, the coordinates of a flow box
  at `p̄`); the apex `−p̄`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSIsotropicApexChart` (no `Causal.*` import, DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-! ## 1. Branches: a continuous function lying on finitely many increasing branches mod `ℤ` -/

section Branch

/-- **An integer value near an integer value is that value**: if `g` is continuous within `S` at
`t`, then near `t`, an integer value of `g` is `g t`. -/
theorem eventually_eq_of_intCast_of_continuousWithinAt {g : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hg : ContinuousWithinAt g S t) :
    ∀ᶠ t' in 𝓝[S] t, (∃ n : ℤ, g t' = n) → g t' = g t := by
  by_cases h : ∃ n : ℤ, g t = n
  · obtain ⟨n, hn⟩ := h
    have hb : ∀ᶠ t' in 𝓝[S] t, g t' ∈ Metric.ball (g t) 1 :=
      hg (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [hb] with t' ht' hm
    obtain ⟨m, hm⟩ := hm
    rw [Metric.mem_ball, Real.dist_eq, hm, hn, ← Int.cast_sub, ← Int.cast_abs] at ht'
    have : |m - n| < 1 := by exact_mod_cast ht'
    have hmn : m = n := by rw [Int.abs_lt_one_iff, sub_eq_zero] at this; exact this
    rw [hm, hn, hmn]
  · have ho : IsOpen (range ((↑) : ℤ → ℝ))ᶜ := Real.isClosed_range_intCast.isOpen_compl
    have hgt : g t ∈ (range ((↑) : ℤ → ℝ))ᶜ := by
      rintro ⟨n, hn⟩; exact h ⟨n, hn.symm⟩
    filter_upwards [hg (ho.mem_nhds hgt)] with t' ht' hm
    obtain ⟨m, hm⟩ := hm
    exact absurd ⟨m, hm.symm⟩ ht'

/-- **The branch through the point**: if near `t`, `f t'` lies on `K₁ (s t') + ℤ` or on
`K₂ (s t') + ℤ`, with `f`, `s` continuous within `S` at `t` and `K₁`, `K₂` continuous, then near `t`
the increment of `f` is the increment of one of the branches through `(t, f t)`. -/
theorem eventually_branch_sub {f s K₁ K₂ : ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hf : ContinuousWithinAt f S t) (hs : ContinuousWithinAt s S t) (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂)
    (h : ∀ᶠ t' in 𝓝[S] t, (∃ n : ℤ, f t' = K₁ (s t') + n) ∨ (∃ n : ℤ, f t' = K₂ (s t') + n)) :
    ∀ᶠ t' in 𝓝[S] t,
      f t' - f t = K₁ (s t') - K₁ (s t) ∨ f t' - f t = K₂ (s t') - K₂ (s t) := by
  have h₁ := eventually_eq_of_intCast_of_continuousWithinAt
    (hf.sub ((hK₁.continuousAt (x := s t)).comp_continuousWithinAt hs))
  have h₂ := eventually_eq_of_intCast_of_continuousWithinAt
    (hf.sub ((hK₂.continuousAt (x := s t)).comp_continuousWithinAt hs))
  filter_upwards [h, h₁, h₂] with t' ht' e₁ e₂
  simp only [Function.comp_apply] at e₁ e₂
  rcases ht' with ⟨n, hn⟩ | ⟨n, hn⟩
  · left
    have := e₁ ⟨n, by rw [hn]; ring⟩
    linarith
  · right
    have := e₂ ⟨n, by rw [hn]; ring⟩
    linarith

/-- From a filter `𝓝[Icc a b] z` to the right of `z`, below `y ≤ b`. -/
theorem eventually_nhdsGT_of_nhdsWithin_Icc {P : ℝ → Prop} {a b z y : ℝ} (hz : z ∈ Icc a b)
    (hzy : z < y) (hyb : y ≤ b) (h : ∀ᶠ t' in 𝓝[Icc a b] z, P t') :
    ∀ᶠ t' in 𝓝[>] z, t' ∈ Ioo z y ∧ P t' := by
  have h' := (eventually_nhdsWithin_iff.1 h).filter_mono (nhdsWithin_le_nhds (s := Ioi z))
  filter_upwards [h', Ioo_mem_nhdsGT hzy] with t' h1 h2
  exact ⟨h2, h1 ⟨hz.1.trans h2.1.le, h2.2.le.trans hyb⟩⟩

/-- **Monotone along increasing branches.** A function `f` continuous on `[a, b]` which near every
point moves like one of two strictly increasing branches `K₁ ∘ s`, `K₂ ∘ s` of a monotone parameter
`s` is monotone on `[a, b]`; and `f x = f y` forces `s x = s y` when `s` is continuous. -/
theorem monotoneOn_of_branches {f s : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hsc : ContinuousOn s (Icc a b)) (hs : MonotoneOn s (Icc a b))
    (hloc : ∀ t ∈ Icc a b, ∃ K₁ K₂ : ℝ → ℝ, StrictMono K₁ ∧ StrictMono K₂ ∧
      ∀ᶠ t' in 𝓝[Icc a b] t,
        f t' - f t = K₁ (s t') - K₁ (s t) ∨ f t' - f t = K₂ (s t') - K₂ (s t)) :
    MonotoneOn f (Icc a b) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → f x = f y → s x = s y := by
  -- the right half of the local property
  have hright : ∀ z ∈ Icc a b, ∀ y, z < y → y ≤ b → ∀ᶠ t' in 𝓝[>] z, t' ∈ Ioo z y ∧
      ∃ K : ℝ → ℝ, StrictMono K ∧ f t' - f z = K (s t') - K (s z) := by
    intro z hz y hzy hyb
    obtain ⟨K₁, K₂, hK₁, hK₂, hev⟩ := hloc z hz
    filter_upwards [eventually_nhdsGT_of_nhdsWithin_Icc hz hzy hyb hev] with t' ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2
    · exact ⟨K₁, hK₁, h2⟩
    · exact ⟨K₂, hK₂, h2⟩
  have hmono : MonotoneOn f (Icc a b) := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have key : Icc x y ⊆ {z | f x ≤ f z} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (show f x ≤ f x from le_rfl) ?_
      · rw [inter_comm]
        exact (hf.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      · rintro z ⟨hz, hzI⟩
        have hzab := hsub (Ico_subset_Icc_self hzI)
        filter_upwards [hright z hzab y hzI.2 hy.2] with t' ⟨ht', K, hK, he⟩
        have hst : s z ≤ s t' := hs hzab ⟨hzab.1.trans ht'.1.le, ht'.2.le.trans hy.2⟩ ht'.1.le
        have := hK.monotone hst
        show f x ≤ f t'
        have hz' : f x ≤ f z := hz
        linarith
    exact key ⟨hxy, le_rfl⟩
  refine ⟨hmono, fun x hx y hy hxy hfxy => ?_⟩
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hconst : ∀ z ∈ Icc x y, f z = f x := fun z hz =>
    le_antisymm (hfxy ▸ hmono (hsub hz) hy hz.2) (hmono hx (hsub hz) hz.1)
  have key : Icc x y ⊆ {z | s z = s x} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (show s x = s x from rfl) ?_
    · rw [inter_comm]
      exact (hsc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    · rintro z ⟨hz, hzI⟩
      have hzab := hsub (Ico_subset_Icc_self hzI)
      filter_upwards [hright z hzab y hzI.2 hy.2] with t' ⟨ht', K, hK, he⟩
      have h1 : f t' = f x := hconst t' ⟨hzI.1.trans ht'.1.le, ht'.2.le⟩
      have h2 : f z = f x := hconst z (Ico_subset_Icc_self hzI)
      have : K (s t') = K (s z) := by linarith
      show s t' = s x
      rw [hK.injective this]
      exact hz
  exact (key ⟨hxy, le_rfl⟩).symm

end Branch

/-! ## 2. The angle chart: continuous branches, and the lift -/

section AngleLift

/-- `𝕄 = ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- **`SO₀(1,2)` on `∂ℍ²₊` in the angle chart, with continuity**: every `A` lifts to a
continuous strictly increasing map (an element of `G̃`). -/
theorem exists_continuous_strictMono_bdAngle_smul (A : Causal.Flat.lorentz 2) :
    ∃ F : ℝ → ℝ, Continuous F ∧ StrictMono F ∧ ∀ x, A • bdAngle x = bdAngle (F x) := by
  obtain ⟨f, hf⟩ := GTilde.toPSL_surjective (pslEquivLorentz.symm A)
  refine ⟨f, GTilde.continuous f, GTilde.strictMono f, fun x => Subtype.ext ?_⟩
  rw [coe_smul_piece, bdAngle, smul_rp1ToBdPlus, ← hf, ← GTilde.proj_apply]
  rfl

theorem continuous_isoCurveAngle {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    Continuous (isoCurveAngle ε (σ : HS 2)) := by
  unfold isoCurveAngle isoCurveTime
  exact ((Real.continuous_arccos.comp (continuous_fst.comp
    (continuous_subtype_val.comp (continuous_isoCurve hε σ.2)))).const_mul 2).neg

/-- **The future `ε`-leaf turns its `ε`-label in the direction `ε`**, with a continuous angle:
`ι_ε [σ + s n] = bdAngle (G s)`, `G` continuous, `s ↦ ε G s` strictly increasing. -/
theorem exists_continuous_bdAngle_isoCurve {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    ∃ G : ℝ → ℝ, Continuous G ∧ StrictMono (fun s => ε * G s) ∧
      ∀ s, dsLabel ε hε (isoCurvePt hε σ s) = bdAngle (G s) := by
  obtain ⟨w₀, hw₀⟩ := rp1ToBdPlus.surjective (dsLabel (-ε) (neg_sq_eq_one hε) σ)
  obtain ⟨x₀, hx₀⟩ := RP1.proj_surjective w₀
  have ha : dsLabel (-ε) (neg_sq_eq_one hε) σ = bdAngle x₀ := by rw [bdAngle, hx₀, hw₀]
  refine ⟨fun s => x₀ + ε * isoCurveAngle ε (σ : HS 2) s / (2 * Real.pi), ?_, ?_, fun s => ?_⟩
  · exact continuous_const.add
      ((continuous_const.mul (continuous_isoCurveAngle hε σ)).div_const _)
  · intro a b hab
    have hm := strictMono_isoCurveAngle hε σ hab
    have hε2 : ε * ε = 1 := by rw [← sq]; exact hε
    have hpi : 0 < 2 * Real.pi := by positivity
    show ε * (x₀ + ε * isoCurveAngle ε (σ : HS 2) a / (2 * Real.pi)) <
      ε * (x₀ + ε * isoCurveAngle ε (σ : HS 2) b / (2 * Real.pi))
    rw [mul_add, mul_add, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, hε2,
      one_mul, one_mul]
    have := div_lt_div_of_pos_right hm hpi
    linarith
  · obtain ⟨h0, h1⟩ := dsLabel_isoCurve_eq_rot hε σ s
    obtain ⟨wb, hwb⟩ := rp1ToBdPlus.surjective (dsLabel ε hε (isoCurvePt hε σ s))
    rw [ha] at h0 h1
    rw [← hwb] at h0 h1 ⊢
    apply Subtype.ext; apply Subtype.ext
    rw [coe_bdAngle]
    rw [coe_bdAngle] at h0 h1
    rw [coe_rp1ToBdPlus] at h0 h1 ⊢
    simp only [mink3_snd_zero, mink3_snd_one] at h0 h1
    set θ := ε * isoCurveAngle ε (σ : HS 2) s
    have e : 2 * Real.pi * (x₀ + θ / (2 * Real.pi)) = 2 * Real.pi * x₀ + θ := by
      field_simp
    show mink3 1 (wb : ℂ).re (wb : ℂ).im =
      mink3 1 (Real.cos (2 * Real.pi * (x₀ + θ / (2 * Real.pi))))
        (Real.sin (2 * Real.pi * (x₀ + θ / (2 * Real.pi))))
    rw [e, Real.cos_add, Real.sin_add, h0, h1]
    congr 1 <;> ring

/-- **The angle chart is the covering `ℝ → ∂ℍ²₊`**: two angles have the same point iff they
differ by an integer. -/
theorem bdAngle_eq_bdAngle_iff {x y : ℝ} : bdAngle x = bdAngle y ↔ ∃ n : ℤ, x = y + n := by
  rw [bdAngle, bdAngle, rp1ToBdPlus.injective.eq_iff, RP1.proj_eq_proj_iff]

theorem exists_int_mul_eq {ε : ℝ} (hε : ε ^ 2 = 1) (n : ℤ) : ∃ m : ℤ, ε * n = m := by
  rcases eq_one_or_neg_one hε with rfl | rfl
  · exact ⟨n, one_mul _⟩
  · exact ⟨-n, by push_cast; ring⟩

/-- **A branch turned in the direction `ε`**: `F` increasing and `ε G` increasing make `ε (F ∘ G)`
increasing. -/
theorem strictMono_mul_comp {ε : ℝ} (hε : ε ^ 2 = 1) {F G : ℝ → ℝ} (hF : StrictMono F)
    (hG : StrictMono fun s => ε * G s) : StrictMono fun s => ε * F (G s) := by
  rcases eq_one_or_neg_one hε with rfl | rfl
  · simp only [one_mul] at hG ⊢
    exact hF.comp hG
  · intro u v huv
    have := hG huv
    simp only [neg_one_mul, neg_lt_neg_iff] at this ⊢
    exact hF this

/-- **A local lift through the angle chart** (`bdAngle` is a covering, `GX.RP1.isCoveringMap_proj`):
a continuous map `φ` to `∂ℍ²₊` and an angle `θ₀` of `φ x₀` give, on an open neighbourhood of `x₀`,
a continuous `Θ` with `bdAngle ∘ Θ = φ` and `Θ x₀ = θ₀`. -/
theorem exists_bdAngle_lift {X : Type*} [TopologicalSpace X] {φ : X → HS.piece 2 .bdPlus}
    (hφ : Continuous φ) {x₀ : X} {θ₀ : ℝ} (h0 : bdAngle θ₀ = φ x₀) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ ∃ Θ : X → ℝ, ContinuousOn Θ V ∧ Θ x₀ = θ₀ ∧
      ∀ x ∈ V, bdAngle (Θ x) = φ x := by
  obtain ⟨e, he0, hpe⟩ := RP1.isLocalHomeomorph_proj θ₀
  set ψ : X → RP1 := fun x => rp1ToBdPlus.symm (φ x) with hψdef
  have hψ : Continuous ψ := rp1ToBdPlus.symm.continuous.comp hφ
  have hψ0 : ψ x₀ = e θ₀ := by
    simp only [ψ]
    rw [← h0, bdAngle, Homeomorph.symm_apply_apply, hpe]
  refine ⟨ψ ⁻¹' e.target, e.open_target.preimage hψ, ?_, fun x => e.symm (ψ x),
    e.continuousOn_symm.comp hψ.continuousOn (fun x hx => hx), ?_, fun x hx => ?_⟩
  · show ψ x₀ ∈ e.target
    rw [hψ0]; exact e.map_source he0
  · show e.symm (ψ x₀) = θ₀
    rw [hψ0, e.left_inv he0]
  · show rp1ToBdPlus (RP1.proj (e.symm (ψ x))) = φ x
    rw [hpe, e.right_inv hx]
    exact Homeomorph.apply_symm_apply _ _

end AngleLift

/-! ## 3. Future arcs inside a set -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M]

/-- **A future `ε`-arc inside `V`**: the data of `IsoFutArc` (`GX.SingularHSStructure.IsoFutArc`,
DEC-280 (b)) with the arc `c '' [a, b]` contained in `V`. -/
def IsoFutArcIn (A : SingularHSStructure M) (ε : ℝ) (V : Set M) (x y : M) : Prop :=
  ∃ e ∈ A.atlas, e x ∈ HS.piece 2 .deSitter ∧ ∃ (c : ℝ → M) (a b : ℝ), a ≤ b ∧
    ContinuousOn c (Icc a b) ∧ c a = x ∧ c b = y ∧
      (∀ t ∈ Icc a b, c t ∈ e.source ∧ e (c t) ∈ isoLeaf ε (e x)) ∧
        (∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → DSLe (e (c t)) (e (c t'))) ∧
          MapsTo c (Icc a b) V

variable {A : SingularHSStructure M} {ε : ℝ} {V : Set M} {x y : M}

theorem IsoFutArcIn.isoFutArc (h : A.IsoFutArcIn ε V x y) : A.IsoFutArc ε x y := by
  obtain ⟨e, he, hd, c, a, b, hab, hc, hca, hcb, hl, hDS, -⟩ := h
  exact ⟨e, he, hd, c, a, b, hab, hc, hca, hcb, hl, hDS⟩

theorem IsoFutArcIn.mono {V' : Set M} (h : A.IsoFutArcIn ε V x y) (hV : V ⊆ V') :
    A.IsoFutArcIn ε V' x y := by
  obtain ⟨e, he, hd, c, a, b, hab, hc, hca, hcb, hl, hDS, hV'⟩ := h
  exact ⟨e, he, hd, c, a, b, hab, hc, hca, hcb, hl, hDS, hV'.mono_right hV⟩

/-- **A piece of a leaf of a chart is a future arc**: `s ↦ e⁻¹ [σ + s n]` over `[a, b]`, inside
`e.target` and `V`. -/
theorem isoFutArcIn_isoCurve (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {a b : ℝ} (hab : a ≤ b)
    (hT : ∀ s ∈ Icc a b, isoCurve ε σ s ∈ e.target) (hV : ∀ s ∈ Icc a b, e.symm (isoCurve ε σ s) ∈ V) :
    A.IsoFutArcIn ε V (e.symm (isoCurve ε σ a)) (e.symm (isoCurve ε σ b)) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hea : e (e.symm (isoCurve ε σ a)) = isoCurve ε σ a := e.right_inv (hT a ha)
  have hleaf : isoLeaf ε (e (e.symm (isoCurve ε σ a))) = isoLeaf ε σ := by
    rw [hea]; exact isoLeaf_eq_of_mem hε hσ (isoCurve_mem_isoLeaf ε σ a)
  refine ⟨e, he, by rw [hea]; exact isoCurve_mem_deSitter hε hσ a, fun s => e.symm (isoCurve ε σ s),
    a, b, hab, e.continuousOn_symm.comp (continuous_isoCurve hε hσ).continuousOn hT, rfl, rfl,
    fun t ht => ⟨e.map_target (hT t ht), ?_⟩, fun t ht t' ht' htt => ?_, hV⟩
  · rw [hleaf, e.right_inv (hT t ht)]; exact isoCurve_mem_isoLeaf ε σ t
  · rw [e.right_inv (hT t ht), e.right_inv (hT t' ht')]
    exact (dsLe_isoCurve_iff hε hσ).2 htt

end SingularHSStructure

/-! ## 4. The lift is monotone along future arcs -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
variable {ε : ℝ} {hε : ε ^ 2 = 1} {s₀ δ : ℝ}

/-- **The core: monotone along a parametrised piece of leaf.** Let `Θ` be a continuous lift on `V`
(inside the tube `{ht < δ}`) of the `ε`-label read over the period from `s₀`
(`bdAngle ∘ Θ = periodLabel`). Along a curve `c` of `V` read in a chart `e` as `[σ + s(t) n]`, `s`
continuous and monotone, `ε Θ ∘ c` is monotone, and it takes equal values only at equal points.
Near each point the label is one of the two branches `A · ι_ε`, `ρ A · ι_ε`
(`IsApexRadius.eventually_periodLabel`), both increasing in the direction `ε`; the branch through
the point serves a whole neighbourhood (`GX.eventually_branch_sub`), whichever side of the seam. -/
theorem IsApexRadius.lift_monotoneOn (h : Δ.IsApexRadius ε hε s₀ δ) {V : Set (BiSusp L)}
    {Θ : BiSusp L → ℝ} (hΘc : ContinuousOn Θ V)
    (hΘ : ∀ x ∈ V, bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x) (hVδ : V ⊆ {x | BiSusp.ht x < δ})
    {e : OpenPartialHomeomorph (BiSusp L) (HS 2)} (he : e ∈ Δ.suspStructure.atlas)
    {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {c : ℝ → BiSusp L} {s : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hsc : ContinuousOn s (Icc a b)) (hs : MonotoneOn s (Icc a b))
    (hsrc : ∀ t ∈ Icc a b, c t ∈ e.source ∧ e (c t) = isoCurve ε σ (s t))
    (hV : MapsTo c (Icc a b) V) :
    MonotoneOn (fun t => ε * Θ (c t)) (Icc a b) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ε * Θ (c x) = ε * Θ (c y) → c x = c y := by
  obtain ⟨G, hGc, hG, eG⟩ := exists_continuous_bdAngle_isoCurve hε ⟨σ, hσ⟩
  have hf : ContinuousOn (fun t => ε * Θ (c t)) (Icc a b) :=
    continuousOn_const.mul (hΘc.comp hc hV)
  have hloc : ∀ t ∈ Icc a b, ∃ K₁ K₂ : ℝ → ℝ, StrictMono K₁ ∧ StrictMono K₂ ∧
      ∀ᶠ t' in 𝓝[Icc a b] t, ε * Θ (c t') - ε * Θ (c t) = K₁ (s t') - K₁ (s t) ∨
        ε * Θ (c t') - ε * Θ (c t) = K₂ (s t') - K₂ (s t) := by
    intro t ht
    have hx := (hsrc t ht).1
    obtain ⟨A, hA⟩ := h.eventually_periodLabel he hx (Δ.notMem_poles_of_mem_source he hx)
      (hVδ (hV ht))
    obtain ⟨F₁, hF₁c, hF₁, eF₁⟩ :=
      exists_continuous_strictMono_bdAngle_smul (A : Causal.Flat.lorentz 2)
    obtain ⟨F₂, hF₂c, hF₂, eF₂⟩ :=
      exists_continuous_strictMono_bdAngle_smul ((Δ.hol * A : GammaP C.pt) : Causal.Flat.lorentz 2)
    refine ⟨fun u => ε * F₁ (G u), fun u => ε * F₂ (G u), strictMono_mul_comp hε hF₁ hG,
      strictMono_mul_comp hε hF₂ hG, ?_⟩
    refine eventually_branch_sub (f := fun t => ε * Θ (c t)) (hf t ht) (hsc t ht)
      (continuous_const.mul (hF₁c.comp hGc)) (continuous_const.mul (hF₂c.comp hGc)) ?_
    have hA' := (hc t ht).tendsto.eventually hA
    filter_upwards [hA', self_mem_nhdsWithin] with t' ht' ht'I
    have hlab : isoLabelExt ε hε (e (c t')) = bdAngle (G (s t')) := by
      rw [(hsrc t' ht'I).2, ← eG]
      exact isoLabelExt_of_deSitter hε (isoCurvePt hε ⟨σ, hσ⟩ (s t'))
    have hΘt := hΘ (c t') (hV ht'I)
    rcases ht'.2 with h2 | h2
    · left
      rw [h2, hlab, eF₁] at hΘt
      obtain ⟨n, hn⟩ := bdAngle_eq_bdAngle_iff.1 hΘt
      obtain ⟨m, hm⟩ := exists_int_mul_eq hε n
      exact ⟨m, by rw [hn, mul_add, hm]; rfl⟩
    · right
      rw [h2, hlab, eF₂] at hΘt
      obtain ⟨n, hn⟩ := bdAngle_eq_bdAngle_iff.1 hΘt
      obtain ⟨m, hm⟩ := exists_int_mul_eq hε n
      exact ⟨m, by rw [hn, mul_add, hm]; rfl⟩
  obtain ⟨hmono, hinj⟩ := monotoneOn_of_branches hf hsc hs hloc
  refine ⟨hmono, fun x hx y hy hxy hfe => ?_⟩
  have hsxy := hinj x hx y hy hxy hfe
  have := (hsrc x hx).2.trans ((congrArg (isoCurve ε σ) hsxy).trans (hsrc y hy).2.symm)
  exact e.injOn (hsrc x hx).1 (hsrc y hy).1 this

/-- **(2) Along every future `ε`-arc in `V`**, given by the data of `IsoFutArc`, `ε Θ` is monotone,
and strictly larger at the end when the ends differ. -/
theorem IsApexRadius.lift_monotoneOn_isoFutArc (h : Δ.IsApexRadius ε hε s₀ δ)
    {V : Set (BiSusp L)} {Θ : BiSusp L → ℝ} (hΘc : ContinuousOn Θ V)
    (hΘ : ∀ x ∈ V, bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x) (hVδ : V ⊆ {x | BiSusp.ht x < δ})
    {e : OpenPartialHomeomorph (BiSusp L) (HS 2)} (he : e ∈ Δ.suspStructure.atlas)
    {c : ℝ → BiSusp L} {a b : ℝ} (hd : e (c a) ∈ HS.piece 2 .deSitter)
    (hc : ContinuousOn c (Icc a b))
    (hl : ∀ t ∈ Icc a b, c t ∈ e.source ∧ e (c t) ∈ isoLeaf ε (e (c a)))
    (hDS : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → DSLe (e (c t)) (e (c t')))
    (hV : MapsTo c (Icc a b) V) :
    MonotoneOn (fun t => ε * Θ (c t)) (Icc a b) ∧
      (a ≤ b → c a ≠ c b → ε * Θ (c a) < ε * Θ (c b)) := by
  set σ := e (c a)
  have hsc : ContinuousOn (fun t => isoParam σ (e (c t))) (Icc a b) :=
    (continuousOn_isoParam σ).comp (e.continuousOn.comp hc fun t ht => (hl t ht).1)
      fun t ht => isoLeaf_subset_deSitter hε hd (hl t ht).2
  have hs : MonotoneOn (fun t => isoParam σ (e (c t))) (Icc a b) := fun t ht t' ht' htt =>
    (dsLe_iff_isoParam_le hε hd (hl t ht).2 (hl t' ht').2).1 (hDS t ht t' ht' htt)
  have hsrc : ∀ t ∈ Icc a b, c t ∈ e.source ∧
      e (c t) = isoCurve ε σ ((fun t => isoParam σ (e (c t))) t) := fun t ht =>
    ⟨(hl t ht).1, (isoCurve_isoParam hε hd (hl t ht).2).symm⟩
  obtain ⟨hmono, hinj⟩ := h.lift_monotoneOn hΘc hΘ hVδ he hd hc hsc hs hsrc hV
  refine ⟨hmono, fun hab hne => ?_⟩
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  exact lt_of_le_of_ne (hmono ha hb hab) fun hfe => hne (hinj a ha b hb hab hfe)

/-- **(2) for the relation**: a future arc inside `V` raises `ε Θ`, strictly between distinct
points. -/
theorem IsApexRadius.lift_le_of_isoFutArcIn (h : Δ.IsApexRadius ε hε s₀ δ)
    {V : Set (BiSusp L)} {Θ : BiSusp L → ℝ} (hΘc : ContinuousOn Θ V)
    (hΘ : ∀ x ∈ V, bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x) (hVδ : V ⊆ {x | BiSusp.ht x < δ})
    {x y : BiSusp L} (hxy : Δ.suspStructure.IsoFutArcIn ε V x y) :
    ε * Θ x ≤ ε * Θ y ∧ (x ≠ y → ε * Θ x < ε * Θ y) := by
  obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, hDS, hV⟩ := hxy
  obtain ⟨hmono, hlt⟩ := h.lift_monotoneOn_isoFutArc hΘc hΘ hVδ he hd hc hl hDS hV
  exact ⟨hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab, hlt hab⟩

/-- **(3) Chains**: along a chain of future arcs inside `V`, `ε Θ` does not decrease, and
increases strictly between distinct ends. -/
theorem IsApexRadius.lift_le_of_transGen (h : Δ.IsApexRadius ε hε s₀ δ)
    {V : Set (BiSusp L)} {Θ : BiSusp L → ℝ} (hΘc : ContinuousOn Θ V)
    (hΘ : ∀ x ∈ V, bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x) (hVδ : V ⊆ {x | BiSusp.ht x < δ})
    {x y : BiSusp L} (hxy : Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε V) x y) :
    ε * Θ x ≤ ε * Θ y ∧ (x ≠ y → ε * Θ x < ε * Θ y) := by
  induction hxy with
  | single hab => exact h.lift_le_of_isoFutArcIn hΘc hΘ hVδ hab
  | @tail b c' _ hbc ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := h.lift_le_of_isoFutArcIn hΘc hΘ hVδ hbc
    refine ⟨h1.trans h3, fun hne => ?_⟩
    by_cases hxb : x = b
    · subst hxb; exact h4 hne
    · exact (h2 hxb).trans_le h3

/-! ## 5. Through `p̄`: the two halves of the apex leaf -/

/-- `𝕄 = ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- **The radial segment over an isotropic point, read in a chart**: for `σ ∈ C.isoL ε` and a
lift `W σ = b n + a p`, `[σ, t]`, `0 < t < t*(σ)`, is `[p + S(t) n]`,
`S(t) = b sin t / (cos t + a sin t)`, with `cos t + a sin t > 0`. -/
theorem mk_eq_isoCurve_of_isoL (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {σ : L}
    (hσL : σ ∈ C.isoL ε) {cL : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄}
    (hW : IsConeLift cL W) (hl : Δ.IsLiftOf cL W) (hσc : σ ∈ cL.source) {a b : ℝ} (hb : b ≠ 0)
    (hWσ : W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) (t : Icc (0 : ℝ) Real.pi)
    (ht0 : 0 < (t : ℝ)) (htT : (t : ℝ) < Δ.apexTime ε σ) :
    BiSusp.mk σ t ∈ (suspChart cL W hW).source ∧ 0 < Real.cos t + a * Real.sin t ∧
      suspChart cL W hW (BiSusp.mk σ t) =
        isoCurve ε C.pt (b * Real.sin t / (Real.cos t + a * Real.sin t)) := by
  have hs := Δ.apexTime_spec hp hε hσL
  have he : suspChart cL W hW ∈ Δ.suspStructure.atlas := ⟨cL, W, hW, hl, rfl⟩
  have htπ : (t : ℝ) < Real.pi := htT.trans hs.1.2
  have hmem : BiSusp.mk σ t ∈ (suspChart cL W hW).source := ⟨(σ, t), ⟨hσc, ht0, htπ⟩, rfl⟩
  have hS := (hs.2 t ht0 htπ).2 htT
  rw [mem_apexSeg_iff hp hε he hmem] at hS
  have hK := (arcPt_mem_isoLeaf_iff_pos hε hp hWσ hb).1 hS
  refine ⟨hmem, hK, ?_⟩
  show arcPt C.pt (W σ) (t : ℝ) = _
  exact arcPt_eq_isoCurve hε hp hWσ hK

/-- **Along the radial segment over an isotropic point**, `ε Θ` moves strictly: up when
`W σ = b n + a p` has `b > 0` (the future isotropic point), down when `b < 0` (the past one). -/
theorem IsApexRadius.lift_radial (h : Δ.IsApexRadius ε hε s₀ δ) {V : Set (BiSusp L)}
    {Θ : BiSusp L → ℝ} (hΘc : ContinuousOn Θ V)
    (hΘ : ∀ x ∈ V, bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x) (hVδ : V ⊆ {x | BiSusp.ht x < δ})
    {σ : L} (hσL : σ ∈ C.isoL ε) {cL : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄}
    (hW : IsConeLift cL W) (hl : Δ.IsLiftOf cL W) (hσc : σ ∈ cL.source) {a b : ℝ} (hb : b ≠ 0)
    (hWσ : W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) {T : ℝ} (hT : T ≤ Δ.apexTime ε σ)
    (hTV : ∀ u ∈ Ioo 0 T, BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u) ∈ V)
    {u u' : ℝ} (hu : 0 < u) (huu : u < u') (hu' : u' < T) :
    (0 < b → ε * Θ (BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u)) <
        ε * Θ (BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u'))) ∧
      (b < 0 → ε * Θ (BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u')) <
        ε * Θ (BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u))) := by
  have hp := h.pt_mem
  have hπ := (Δ.apexTime_spec hp hε hσL).1.2
  set e := suspChart cL W hW
  have he : e ∈ Δ.suspStructure.atlas := ⟨cL, W, hW, hl, rfl⟩
  set r : ℝ → BiSusp L := fun v => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le v) with hr
  have hrc : Continuous r :=
    BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  set D : ℝ → ℝ := fun v => Real.cos v + a * Real.sin v
  set S : ℝ → ℝ := fun v => b * Real.sin v / D v
  have hval : ∀ v ∈ Ioo 0 T, (projIcc 0 Real.pi Real.pi_pos.le v : ℝ) = v := fun v hv =>
    coe_projIcc_of_mem ⟨hv.1.le, (hv.2.trans_le (hT.trans hπ.le)).le⟩
  have hdat : ∀ v ∈ Ioo 0 T, r v ∈ e.source ∧ 0 < D v ∧ e (r v) = isoCurve ε C.pt (S v) := by
    intro v hv
    have h1 := Δ.mk_eq_isoCurve_of_isoL hp hε hσL hW hl hσc hb hWσ
      (projIcc 0 Real.pi Real.pi_pos.le v) (by rw [hval v hv]; exact hv.1)
      (by rw [hval v hv]; exact hv.2.trans_le hT)
    rw [hval v hv] at h1
    exact h1
  have hcmp : ∀ v ∈ Ioo 0 T, ∀ v' ∈ Ioo 0 T, v ≤ v' →
      Real.sin v * D v' ≤ Real.sin v' * D v := by
    intro v hv v' hv' hvv
    have := sin_mul_cos_le_of_le hvv (by linarith [hv.1, hv'.2, hT, hπ])
    simp only [D]
    nlinarith [this]
  have hDcont : ∀ {I : Set ℝ}, I ⊆ Ioo 0 T → ContinuousOn S I := fun {I} hI =>
    ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => (hdat v (hI hv)).2.1.ne'
  have hne : r u ≠ r u' := by
    intro heq
    have hu0 : u ∈ Ioo 0 T := ⟨hu, huu.trans hu'⟩
    have hu0' : u' ∈ Ioo 0 T := ⟨hu.trans huu, hu'⟩
    have := (BiSusp.eq_of_mk_eq_mk_of_pos (by rw [hval u hu0]; exact hu)
      (by rw [hval u hu0]; linarith [hu0.2, hT, hπ]) heq).2
    have := congrArg Subtype.val this
    rw [hval u hu0, hval u' hu0'] at this
    exact huu.ne this
  refine ⟨fun hb0 => ?_, fun hb0 => ?_⟩
  · have hsub : Icc u u' ⊆ Ioo 0 T := fun v hv => ⟨hu.trans_le hv.1, hv.2.trans_lt hu'⟩
    have hs : MonotoneOn S (Icc u u') := by
      intro v hv v' hv' hvv
      have h1 := (hdat v (hsub hv)).2.1
      have h2 := (hdat v' (hsub hv')).2.1
      have h3 := hcmp v (hsub hv) v' (hsub hv') hvv
      simp only [S]
      rw [div_le_div_iff₀ h1 h2]
      nlinarith [mul_le_mul_of_nonneg_left h3 hb0.le]
    obtain ⟨hmono, hinj⟩ := h.lift_monotoneOn hΘc hΘ hVδ he hp hrc.continuousOn (hDcont hsub) hs
      (fun v hv => ⟨(hdat v (hsub hv)).1, (hdat v (hsub hv)).2.2⟩) (fun v hv => hTV v (hsub hv))
    have hl1 : u ∈ Icc u u' := ⟨le_rfl, huu.le⟩
    have hl2 : u' ∈ Icc u u' := ⟨huu.le, le_rfl⟩
    exact lt_of_le_of_ne (hmono hl1 hl2 huu.le) fun hfe => hne (hinj u hl1 u' hl2 huu.le hfe)
  · have hsub : ∀ v ∈ Icc (-u') (-u), -v ∈ Ioo 0 T := fun v hv =>
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hs : MonotoneOn (fun v => S (-v)) (Icc (-u') (-u)) := by
      intro v hv v' hv' hvv
      have h1 := (hdat (-v) (hsub v hv)).2.1
      have h2 := (hdat (-v') (hsub v' hv')).2.1
      have h3 := hcmp (-v') (hsub v' hv') (-v) (hsub v hv) (by linarith)
      simp only [S]
      rw [div_le_div_iff₀ h1 h2]
      nlinarith [mul_le_mul_of_nonpos_left h3 hb0.le]
    have hsc : ContinuousOn (fun v => S (-v)) (Icc (-u') (-u)) :=
      (hDcont (I := Ioo 0 T) subset_rfl).comp continuous_neg.continuousOn hsub
    obtain ⟨hmono, hinj⟩ := h.lift_monotoneOn hΘc hΘ hVδ he hp
      (c := fun v => r (-v)) (hrc.comp continuous_neg).continuousOn hsc hs
      (fun v hv => ⟨(hdat (-v) (hsub v hv)).1, (hdat (-v) (hsub v hv)).2.2⟩)
      (fun v hv => hTV (-v) (hsub v hv))
    have hl1 : -u' ∈ Icc (-u') (-u) := ⟨le_rfl, by linarith⟩
    have hl2 : -u ∈ Icc (-u') (-u) := ⟨by linarith, le_rfl⟩
    have hm := hmono hl1 hl2 (by linarith)
    have hi := hinj (-u') hl1 (-u) hl2 (by linarith)
    simp only [neg_neg] at hm hi
    exact lt_of_le_of_ne hm fun hfe => hne (hi hfe).symm

/-- **One half of the apex leaf against `p̄`**: over the future isotropic point (`b > 0`),
`ε Θ p̄ < ε Θ [σ, u]`; over the past one (`b < 0`), `ε Θ [σ, u] < ε Θ p̄`. -/
theorem IsApexRadius.lift_radial_apex (h : Δ.IsApexRadius ε hε s₀ δ) {V : Set (BiSusp L)}
    {Θ : BiSusp L → ℝ} (hΘc : ContinuousOn Θ V) (hN : V ∈ 𝓝 C.apexNorth)
    (hΘ : ∀ x ∈ V, bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x) (hVδ : V ⊆ {x | BiSusp.ht x < δ})
    {σ : L} (hσL : σ ∈ C.isoL ε) {cL : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄}
    (hW : IsConeLift cL W) (hl : Δ.IsLiftOf cL W) (hσc : σ ∈ cL.source) {a b : ℝ} (hb : b ≠ 0)
    (hWσ : W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) {T : ℝ} (hT : T ≤ Δ.apexTime ε σ)
    (hTV : ∀ u ∈ Ioo 0 T, BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u) ∈ V)
    {u : ℝ} (hu : 0 < u) (huT : u < T) :
    (0 < b → ε * Θ C.apexNorth < ε * Θ (BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u))) ∧
      (b < 0 → ε * Θ (BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u)) < ε * Θ C.apexNorth) := by
  set r : ℝ → BiSusp L := fun v => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le v) with hr
  have hrc : Continuous r :=
    BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  have hr0 : r 0 = C.apexNorth := by
    simp only [r, projIcc_left]
    exact mk_zero_eq_apexNorth C σ
  have hlim : Tendsto (fun v => ε * Θ (r v)) (𝓝[>] 0) (𝓝 (ε * Θ C.apexNorth)) := by
    have h1 : Tendsto r (𝓝 0) (𝓝 C.apexNorth) := hr0 ▸ hrc.tendsto 0
    exact (((hΘc.continuousAt hN).tendsto.comp h1).const_mul ε).mono_left nhdsWithin_le_nhds
  have hu2 : 0 < u / 2 := by linarith
  have hev : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioo 0 (u / 2) := Ioo_mem_nhdsGT hu2
  refine ⟨fun hb0 => ?_, fun hb0 => ?_⟩
  · have h1 : ε * Θ C.apexNorth ≤ ε * Θ (r (u / 2)) := by
      refine le_of_tendsto hlim ?_
      filter_upwards [hev] with v hv
      exact ((h.lift_radial hΘc hΘ hVδ hσL hW hl hσc hb hWσ hT hTV hv.1 hv.2
        (by linarith)).1 hb0).le
    exact h1.trans_lt ((h.lift_radial hΘc hΘ hVδ hσL hW hl hσc hb hWσ hT hTV hu2
      (by linarith) huT).1 hb0)
  · have h1 : ε * Θ (r (u / 2)) ≤ ε * Θ C.apexNorth := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [hev] with v hv
      exact ((h.lift_radial hΘc hΘ hVδ hσL hW hl hσc hb hWσ hT hTV hv.1 hv.2
        (by linarith)).2 hb0).le
    exact ((h.lift_radial hΘc hΘ hVδ hσL hW hl hσc hb hWσ hT hTV hu2
      (by linarith) huT).2 hb0).trans_le h1

/-- **(4) Through `p̄`**: for `σ₊` over the future and `σ₋` over the past `ε`-isotropic direction
of `p`, there is `t₀ > 0` with `ε Θ [σ₋, t] < ε Θ p̄ < ε Θ [σ₊, t′]` for `0 < t, t′ < t₀`. -/
theorem IsApexRadius.lift_apex (h : Δ.IsApexRadius ε hε s₀ δ) {V : Set (BiSusp L)}
    {Θ : BiSusp L → ℝ} (hVo : IsOpen V) (hN : C.apexNorth ∈ V) (hΘc : ContinuousOn Θ V)
    (hΘ : ∀ x ∈ V, bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x) (hVδ : V ⊆ {x | BiSusp.ht x < δ})
    {σp σm : L} (hσp : σp ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))))
    (hσm : σm ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄)))) :
    ∃ t₀ > 0, ∀ t t' : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < t₀ → 0 < (t' : ℝ) →
      (t' : ℝ) < t₀ → ε * Θ (BiSusp.mk σm t) < ε * Θ C.apexNorth ∧
        ε * Θ C.apexNorth < ε * Θ (BiSusp.mk σp t') := by
  have hp := h.pt_mem
  obtain ⟨cL, W, hW, hl, hσc, hd⟩ := Δ.exists_chart_lift_of_chartFiber hp hε (Or.inl rfl) hσp
  obtain ⟨b, a, hb, hWσ⟩ := exists_eq_isoDir_add_of_dirOf_eq hε hp (hW.tpMk_ne σp hσc) hd
  obtain ⟨cL', W', hW', hl', hσc', hd'⟩ :=
    Δ.exists_chart_lift_of_chartFiber hp hε (Or.inr rfl) hσm
  obtain ⟨b', a', hb', hWσ'⟩ :=
    exists_eq_isoDir_add_of_dirOf_eq_neg hε hp (hW'.tpMk_ne σm hσc') hd'
  have hpL := chartFiber_subset_isoL_future hσp
  have hmL := chartFiber_subset_isoL_past hσm
  have hTp := (Δ.apexTime_spec hp hε hpL).1.1
  have hTm := (Δ.apexTime_spec hp hε hmL).1.1
  have hcont : ∀ σ : L, Continuous fun v : ℝ => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le v) :=
    fun σ => BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  have hr0 : ∀ σ : L, BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le 0) = C.apexNorth := fun σ => by
    rw [projIcc_left]; exact mk_zero_eq_apexNorth C σ
  have hev : ∀ σ : L, ∀ᶠ v in 𝓝 (0 : ℝ), BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le v) ∈ V :=
    fun σ => (hcont σ).continuousAt.preimage_mem_nhds (by rw [hr0 σ]; exact hVo.mem_nhds hN)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 ((hev σp).and (hev σm))
  set t₀ := min η (min (Δ.apexTime ε σp) (Δ.apexTime ε σm))
  have ht₀ : 0 < t₀ := lt_min hη (lt_min hTp hTm)
  have hin : ∀ u ∈ Ioo 0 t₀, BiSusp.mk σp (projIcc 0 Real.pi Real.pi_pos.le u) ∈ V ∧
      BiSusp.mk σm (projIcc 0 Real.pi Real.pi_pos.le u) ∈ V := fun u hu =>
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans_le (min_le_left _ _))
  refine ⟨t₀, ht₀, fun t t' ht ht₀' ht' ht₀'' => ⟨?_, ?_⟩⟩
  · have := (h.lift_radial_apex hΘc (hVo.mem_nhds hN) hΘ hVδ hmL hW' hl' hσc' hb'.ne hWσ'
      (T := t₀) ((min_le_right _ _).trans (min_le_right _ _)) (fun u hu => (hin u hu).2) ht
      ht₀').2 hb'
    rwa [projIcc_val] at this
  · have := (h.lift_radial_apex hΘc (hVo.mem_nhds hN) hΘ hVδ hpL hW hl hσc hb.ne' hWσ
      (T := t₀) ((min_le_right _ _).trans (min_le_left _ _)) (fun u hu => (hin u hu).1) ht'
      ht₀'').1 hb
    rwa [projIcc_val] at this

end GammaLinkCircle.DevData

/-! ## 6. Arcs through a regular point -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ}

/-- **A future arc through every regular de Sitter point of an open set**, with distinct ends,
cut at the point. -/
theorem exists_isoFutArcIn_through (hε : ε ^ 2 = 1) {V : Set M} (hVo : IsOpen V) {z : M}
    (hz : z ∈ A.regDeSitter) (hzV : z ∈ V) :
    ∃ x y, A.IsoFutArcIn ε V x y ∧ A.IsoFutArcIn ε V x z ∧ A.IsoFutArcIn ε V z y ∧
      x ≠ z ∧ z ≠ y := by
  obtain ⟨e, he, hze, hd⟩ := hz
  have hcur := continuous_isoCurve hε hd (ε := ε)
  have hT0 : isoCurve ε (e z) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hze
  have hc0 : e.symm (isoCurve ε (e z) 0) = z := by rw [isoCurve_zero, e.left_inv hze]
  have hcc : ContinuousAt (fun s => e.symm (isoCurve ε (e z) s)) 0 :=
    ContinuousAt.comp (g := e.symm) (e.continuousAt_symm hT0) hcur.continuousAt
  have ev1 : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e z) s ∈ e.target :=
    hcur.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hT0)
  have ev2 : ∀ᶠ s in 𝓝 (0 : ℝ), e.symm (isoCurve ε (e z) s) ∈ V :=
    hcc.preimage_mem_nhds (by rw [hc0]; exact hVo.mem_nhds hzV)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  have hmem : ∀ s ∈ Icc (-(r / 2)) (r / 2),
      isoCurve ε (e z) s ∈ e.target ∧ e.symm (isoCurve ε (e z) s) ∈ V := fun s hs =>
    hball (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  have hsub1 : Icc (-(r / 2)) 0 ⊆ Icc (-(r / 2)) (r / 2) := Icc_subset_Icc le_rfl hr2.le
  have hsub2 : Icc 0 (r / 2) ⊆ Icc (-(r / 2)) (r / 2) := Icc_subset_Icc (by linarith) le_rfl
  have hne : ∀ s, s ≠ 0 → isoCurve ε (e z) s ∈ e.target →
      e.symm (isoCurve ε (e z) s) ≠ z := fun s hs hT heq => by
    have h1 : isoCurve ε (e z) s = isoCurve ε (e z) 0 := by
      rw [← e.right_inv hT, heq, isoCurve_zero]
    exact hs (isoCurve_injective hε hd h1)
  have a1 := isoFutArcIn_isoCurve (A := A) hε he hd (by linarith)
    (fun s hs => (hmem s hs).1) (fun s hs => (hmem s hs).2)
  have a2 := isoFutArcIn_isoCurve (A := A) hε he hd (by linarith : -(r / 2) ≤ 0)
    (fun s hs => (hmem s (hsub1 hs)).1) (fun s hs => (hmem s (hsub1 hs)).2)
  have a3 := isoFutArcIn_isoCurve (A := A) hε he hd hr2.le
    (fun s hs => (hmem s (hsub2 hs)).1) (fun s hs => (hmem s (hsub2 hs)).2)
  rw [hc0] at a2 a3
  refine ⟨_, _, a1, a2, a3, hne _ (by linarith) (hmem _ ⟨le_rfl, by linarith⟩).1,
    fun h => hne _ hr2.ne' (hmem _ ⟨by linarith, le_rfl⟩).1 h.symm⟩

end SingularHSStructure

/-! ## 7. The theorem -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
variable {ε : ℝ} {hε : ε ^ 2 = 1} {s₀ s₁ δ : ℝ}

/-- `𝕄 = ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- **The points of the tube are regular de Sitter points**: `[E s, t]`, `0 < t ≤ δ`, `δ` a good
radius. -/
theorem IsApexRadius.mk_mem_regDeSitter {η : ℝ} {hη : η ^ 2 = 1} (h : Δ.IsApexRadius η hη s₀ δ)
    (s : ℝ) (t : Icc (0 : ℝ) Real.pi) (ht0 : 0 < (t : ℝ)) (htδ : (t : ℝ) ≤ δ) :
    BiSusp.mk (Δ.E s) t ∈ Δ.suspStructure.regDeSitter := by
  have htπ : (t : ℝ) < Real.pi := by linarith [h.le, Real.pi_pos]
  have hx : BiSusp.mk (Δ.E s) t ∉ Δ.suspStructure.sing := by
    show _ ∉ BiSusp.poles L
    rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]
    exact ⟨ht0, htπ⟩
  obtain ⟨e, he, hxe⟩ := Δ.suspStructure.exists_chart hx
  obtain ⟨g, hg⟩ := eventually_chart_lift' (Δ := Δ) (X := Unit) he (ŝ := fun _ => s)
    continuous_const (τ := fun _ => t) (x₀ := ()) ht0 htπ hxe
  refine ⟨e, he, hxe, ?_⟩
  rw [hg.self_of_nhds]
  exact (HS.smul_mem_piece_iff _).2 (h.arcPt_mem s ⟨ht0.le, htδ⟩)

/-- **The time orientation of the apex chart** (T-bbs-ds-apex-chart-orientation; BBS l.2027–2028,
« regular oriented foliations », item (iii) of T-bbs-ds-isotropic-spacelike; DEC-280 (b)). Let
`Φ = Δ.apexLabelPair ε hε s₀ s₁ δ` be the apex chart and `U` any open neighbourhood of `p̄` in the
tube `{ht < δ}` (the `U` of `ApexChartData.exists_isOpenEmbedding` is one). Then on an open
`U′`, `p̄ ∈ U′ ⊆ U`, there is a continuous lift `Θ` of the first factor through the angle chart
(`bdAngle ∘ Θ = Φ₁`), and
* **(2)** along every future `ε`-arc in `U′` (the data of `IsoFutArc`), `ε Θ` is monotone, strictly
  larger at the end when the ends differ — across the seam `{[E s₀, t]}` of the `ε`-label too;
* **(3)** along every chain of such arcs, `ε Θ x ≤ ε Θ y`, strictly when `x ≠ y`;
* **(4)** through `p̄`: for `σ₊` over the future and `σ₋` over the past `ε`-isotropic direction,
  `ε Θ [σ₋, t] < ε Θ p̄ < ε Θ [σ₊, t′]` for `0 < t, t′ < t₀`. -/
theorem ApexChartData.apexOrientation (h : Δ.ApexChartData ε hε s₀ s₁ δ) {U : Set (BiSusp L)}
    (hUo : IsOpen U) (hU0 : C.apexNorth ∈ U) (hUδ : U ⊆ {x | BiSusp.ht x < δ}) :
    ∃ U' : Set (BiSusp L), IsOpen U' ∧ C.apexNorth ∈ U' ∧ U' ⊆ U ∧
      ∃ Θ : BiSusp L → ℝ, ContinuousOn Θ U' ∧
        bdAngle (Θ C.apexNorth) = isoLabelExt ε hε C.pt ∧
        (∀ x ∈ U', bdAngle (Θ x) = (Δ.apexLabelPair ε hε s₀ s₁ δ x).1) ∧
        (∀ e ∈ Δ.suspStructure.atlas, ∀ (c : ℝ → BiSusp L) (a b : ℝ),
          e (c a) ∈ HS.piece 2 .deSitter → ContinuousOn c (Icc a b) →
          (∀ t ∈ Icc a b, c t ∈ e.source ∧ e (c t) ∈ isoLeaf ε (e (c a))) →
          (∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → DSLe (e (c t)) (e (c t'))) →
          MapsTo c (Icc a b) U' →
            MonotoneOn (fun t => ε * Θ (c t)) (Icc a b) ∧
              (a ≤ b → c a ≠ c b → ε * Θ (c a) < ε * Θ (c b))) ∧
        (∀ x y, Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε U') x y →
          ε * Θ x ≤ ε * Θ y ∧ (x ≠ y → ε * Θ x < ε * Θ y)) ∧
        (∀ σp ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))),
          ∀ σm ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))),
          ∃ t₀ > 0, ∀ t t' : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < t₀ → 0 < (t' : ℝ) →
            (t' : ℝ) < t₀ → ε * Θ (BiSusp.mk σm t) < ε * Θ C.apexNorth ∧
              ε * Θ C.apexNorth < ε * Θ (BiSusp.mk σp t')) := by
  obtain ⟨w₀, hw₀⟩ := rp1ToBdPlus.surjective (Δ.periodLabel ε hε s₀ δ C.apexNorth)
  obtain ⟨θ₀, hθ₀⟩ := RP1.proj_surjective w₀
  obtain ⟨V, hVo, hV0, Θ, hΘc, hΘ0, hΘ⟩ := exists_bdAngle_lift (continuous_periodLabel h.r₀)
    (x₀ := C.apexNorth) (θ₀ := θ₀) (by rw [bdAngle, hθ₀, hw₀])
  have hU'o : IsOpen (U ∩ V) := hUo.inter hVo
  have hU'0 : C.apexNorth ∈ U ∩ V := ⟨hU0, hV0⟩
  have hΘc' : ContinuousOn Θ (U ∩ V) := hΘc.mono inter_subset_right
  have hΘ' : ∀ x ∈ U ∩ V, bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x := fun x hx => hΘ x hx.2
  have hδ' : U ∩ V ⊆ {x | BiSusp.ht x < δ} := inter_subset_left.trans hUδ
  refine ⟨U ∩ V, hU'o, hU'0, inter_subset_left, Θ, hΘc', ?_, hΘ', ?_, ?_, ?_⟩
  · rw [hΘ C.apexNorth hV0, periodLabel_apexNorth]
  · intro e he c a b hd hc hl hDS hV
    exact h.r₀.lift_monotoneOn_isoFutArc hΘc' hΘ' hδ' he hd hc hl hDS hV
  · intro x y hxy
    exact h.r₀.lift_le_of_transGen hΘc' hΘ' hδ' hxy
  · intro σp hσp σm hσm
    exact h.r₀.lift_apex hU'o hU'0 hΘc' hΘ' hδ' hσp hσm

/-- **With the chart**: the `U` of `ApexChartData.exists_isOpenEmbedding` (degree `2`), on which
`Φ` is an open embedding, carries the orientation of `ApexChartData.apexOrientation`. -/
theorem ApexChartData.exists_isOpenEmbedding_orientation (hdeg : C.linkType.degree = 2)
    (h : Δ.ApexChartData ε hε s₀ s₁ δ) :
    ∃ U : Set (BiSusp L), IsOpen U ∧ C.apexNorth ∈ U ∧ U ⊆ {x | BiSusp.ht x < δ} ∧
      Topology.IsOpenEmbedding (U.restrict (Δ.apexLabelPair ε hε s₀ s₁ δ)) ∧
      ∃ U' : Set (BiSusp L), IsOpen U' ∧ C.apexNorth ∈ U' ∧ U' ⊆ U ∧
        ∃ Θ : BiSusp L → ℝ, ContinuousOn Θ U' ∧
          (∀ x ∈ U', bdAngle (Θ x) = (Δ.apexLabelPair ε hε s₀ s₁ δ x).1) ∧
          (∀ x y, Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε U') x y →
            ε * Θ x ≤ ε * Θ y ∧ (x ≠ y → ε * Θ x < ε * Θ y)) ∧
          (∀ σp ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))),
            ∀ σm ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))),
            ∃ t₀ > 0, ∀ t t' : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < t₀ → 0 < (t' : ℝ) →
              (t' : ℝ) < t₀ → ε * Θ (BiSusp.mk σm t) < ε * Θ C.apexNorth ∧
                ε * Θ C.apexNorth < ε * Θ (BiSusp.mk σp t')) := by
  obtain ⟨U, hUo, hU0, hUδ, hemb⟩ := h.exists_isOpenEmbedding hdeg
  obtain ⟨U', hU'o, hU'0, hU'U, Θ, hΘc, -, hΘ, -, h3, h4⟩ := h.apexOrientation hUo hU0 hUδ
  exact ⟨U, hUo, hU0, hUδ, hemb, U', hU'o, hU'0, hU'U, Θ, hΘc, hΘ, h3, h4⟩

/-- **A seam crossing**: at every height `0 < t₁` small enough, a future `ε`-arc in `U′` passes
through the point `[E s₀, t₁]` of the seam of the `ε`-label, with distinct ends, and `ε Θ` rises
strictly through it. -/
theorem ApexChartData.exists_seam_crossing (h : Δ.ApexChartData ε hε s₀ s₁ δ)
    {U' : Set (BiSusp L)} (hU'o : IsOpen U') (hU'0 : C.apexNorth ∈ U')
    (hU'δ : U' ⊆ {x | BiSusp.ht x < δ}) {Θ : BiSusp L → ℝ} (hΘc : ContinuousOn Θ U')
    (hΘ : ∀ x ∈ U', bdAngle (Θ x) = (Δ.apexLabelPair ε hε s₀ s₁ δ x).1) :
    ∃ t₁ : Icc (0 : ℝ) Real.pi, 0 < (t₁ : ℝ) ∧ ∃ x y : BiSusp L,
      Δ.suspStructure.IsoFutArcIn ε U' x y ∧
      Δ.suspStructure.IsoFutArcIn ε U' x (BiSusp.mk (Δ.E s₀) t₁) ∧
      Δ.suspStructure.IsoFutArcIn ε U' (BiSusp.mk (Δ.E s₀) t₁) y ∧ x ≠ y ∧
      ε * Θ x < ε * Θ (BiSusp.mk (Δ.E s₀) t₁) ∧ ε * Θ (BiSusp.mk (Δ.E s₀) t₁) < ε * Θ y := by
  have hΘ' : ∀ x ∈ U', bdAngle (Θ x) = Δ.periodLabel ε hε s₀ δ x := hΘ
  have hcont : Continuous fun v : ℝ =>
      BiSusp.mk (Δ.E s₀) (projIcc 0 Real.pi Real.pi_pos.le v) :=
    BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  have hr0 : BiSusp.mk (Δ.E s₀) (projIcc 0 Real.pi Real.pi_pos.le 0) = C.apexNorth := by
    rw [projIcc_left]; exact mk_zero_eq_apexNorth C _
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (by rw [hr0]; exact hU'o.mem_nhds hU'0))
  have hδ := h.r₀.pos
  set v := min (η / 2) δ
  have hv0 : 0 < v := lt_min (by linarith) hδ
  have hvπ : v ∈ Icc (0 : ℝ) Real.pi :=
    ⟨hv0.le, (min_le_right _ _).trans (h.r₀.le.trans (by linarith [Real.pi_pos]))⟩
  set t₁ := projIcc 0 Real.pi Real.pi_pos.le v
  have ht₁ : (t₁ : ℝ) = v := coe_projIcc_of_mem hvπ
  have hzV : BiSusp.mk (Δ.E s₀) t₁ ∈ U' := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hv0]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hreg := h.r₀.mk_mem_regDeSitter s₀ t₁ (by rw [ht₁]; exact hv0)
    (by rw [ht₁]; exact min_le_right _ _)
  obtain ⟨x, y, hxy, hxz, hzy, hxz', hzy'⟩ :=
    SingularHSStructure.exists_isoFutArcIn_through hε hU'o hreg hzV
  have l1 := (h.r₀.lift_le_of_isoFutArcIn hΘc hΘ' hU'δ hxz).2 hxz'
  have l2 := (h.r₀.lift_le_of_isoFutArcIn hΘc hΘ' hU'δ hzy).2 hzy'
  exact ⟨t₁, by rw [ht₁]; exact hv0, x, y, hxy, hxz, hzy, fun hxy' => by
    rw [hxy'] at l1; exact lt_asymm l1 l2, l1, l2⟩

end GammaLinkCircle.DevData

/-! ## 8. Instances -/

section Instances

/-- `𝕄 = ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- **At a degree-`2` circle with its two isotropic points**: for every developing datum and both
`ε`, the apex chart, its lift `Θ`, a seam crossing with `ε Θ` rising strictly, and (4). -/
theorem apexOrientation_of_fibres {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hdeg : C.linkType.degree = 2) (Δ : C.DevData) {ε : ℝ}
    (hε : ε ^ 2 = 1) {σp σm : L} (hσp : σp ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))))
    (hσm : σm ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄)))) :
    ∃ s₀ s₁ δ : ℝ, Δ.ApexChartData ε hε s₀ s₁ δ ∧
      ∃ U' : Set (BiSusp L), IsOpen U' ∧ C.apexNorth ∈ U' ∧
        ∃ Θ : BiSusp L → ℝ, ContinuousOn Θ U' ∧
          (∀ x ∈ U', bdAngle (Θ x) = (Δ.apexLabelPair ε hε s₀ s₁ δ x).1) ∧
          (∃ t₁ : Icc (0 : ℝ) Real.pi, 0 < (t₁ : ℝ) ∧ ∃ x y : BiSusp L,
            Δ.suspStructure.IsoFutArcIn ε U' x y ∧
            Δ.suspStructure.IsoFutArcIn ε U' x (BiSusp.mk (Δ.E s₀) t₁) ∧
            Δ.suspStructure.IsoFutArcIn ε U' (BiSusp.mk (Δ.E s₀) t₁) y ∧ x ≠ y ∧
            ε * Θ x < ε * Θ (BiSusp.mk (Δ.E s₀) t₁) ∧
            ε * Θ (BiSusp.mk (Δ.E s₀) t₁) < ε * Θ y) ∧
          ∃ t₀ > 0, ∀ t t' : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < t₀ → 0 < (t' : ℝ) →
            (t' : ℝ) < t₀ → ε * Θ (BiSusp.mk σm t) < ε * Θ C.apexNorth ∧
              ε * Θ C.apexNorth < ε * Θ (BiSusp.mk σp t') := by
  obtain ⟨s₀, s₁, δ, -, h⟩ := Δ.exists_apexChartData hε hp hdeg one_pos
  obtain ⟨U, hUo, hU0, hUδ, -⟩ := h.exists_isOpenEmbedding hdeg
  obtain ⟨U', hU'o, hU'0, hU'U, Θ, hΘc, -, hΘ, -, -, h4⟩ := h.apexOrientation hUo hU0 hUδ
  exact ⟨s₀, s₁, δ, h, U', hU'o, hU'0, Θ, hΘc, hΘ,
    h.exists_seam_crossing hU'o hU'0 (hU'U.trans hUδ) hΘc hΘ, h4 σp hσp σm hσm⟩

/-- **The instance at `isoBasePt = [(0, 1, 0)]`** (a positive and a negative space-like link of
degree `2`, `exists_spacelike_degree_two_mul` at `k = 1`): for every developing datum and both `ε`,
the isotropic points `σ₊ ≠ σ₋` exist, and the apex chart carries a lift `Θ` with a seam crossing
along which `ε Θ` rises strictly and with `ε Θ [σ₋, t] < ε Θ p̄ < ε Θ [σ₊, t′]`. -/
theorem apexOrientation_instance :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.IsSpacelikePositive ∧ C.linkType.degree = 2 ∧
      ∀ (Δ : C.DevData) (ε : ℝ) (hε : ε ^ 2 = 1), ∃ σp σm : L, σp ≠ σm ∧
        σp ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))) ∧
        σm ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))) ∧
        ∃ s₀ s₁ δ : ℝ, Δ.ApexChartData ε hε s₀ s₁ δ ∧
        ∃ U' : Set (BiSusp L), IsOpen U' ∧ C.apexNorth ∈ U' ∧
          ∃ Θ : BiSusp L → ℝ, ContinuousOn Θ U' ∧
            (∀ x ∈ U', bdAngle (Θ x) = (Δ.apexLabelPair ε hε s₀ s₁ δ x).1) ∧
            (∃ t₁ : Icc (0 : ℝ) Real.pi, 0 < (t₁ : ℝ) ∧ ∃ x y : BiSusp L,
              Δ.suspStructure.IsoFutArcIn ε U' x y ∧
              Δ.suspStructure.IsoFutArcIn ε U' x (BiSusp.mk (Δ.E s₀) t₁) ∧
              Δ.suspStructure.IsoFutArcIn ε U' (BiSusp.mk (Δ.E s₀) t₁) y ∧ x ≠ y ∧
              ε * Θ x < ε * Θ (BiSusp.mk (Δ.E s₀) t₁) ∧
              ε * Θ (BiSusp.mk (Δ.E s₀) t₁) < ε * Θ y) ∧
            ∃ t₀ > 0, ∀ t t' : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < t₀ →
              0 < (t' : ℝ) → (t' : ℝ) < t₀ → ε * Θ (BiSusp.mk σm t) < ε * Θ C.apexNorth ∧
                ε * Θ C.apexNorth < ε * Θ (BiSusp.mk σp t')) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.IsSpacelikeNegative ∧ C.linkType.degree = 2 ∧
      ∀ (Δ : C.DevData) (ε : ℝ) (hε : ε ^ 2 = 1), ∃ σp σm : L, σp ≠ σm ∧
        σp ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))) ∧
        σm ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))) ∧
        ∃ s₀ s₁ δ : ℝ, Δ.ApexChartData ε hε s₀ s₁ δ ∧
        ∃ U' : Set (BiSusp L), IsOpen U' ∧ C.apexNorth ∈ U' ∧
          ∃ Θ : BiSusp L → ℝ, ContinuousOn Θ U' ∧
            (∀ x ∈ U', bdAngle (Θ x) = (Δ.apexLabelPair ε hε s₀ s₁ δ x).1) ∧
            (∃ t₁ : Icc (0 : ℝ) Real.pi, 0 < (t₁ : ℝ) ∧ ∃ x y : BiSusp L,
              Δ.suspStructure.IsoFutArcIn ε U' x y ∧
              Δ.suspStructure.IsoFutArcIn ε U' x (BiSusp.mk (Δ.E s₀) t₁) ∧
              Δ.suspStructure.IsoFutArcIn ε U' (BiSusp.mk (Δ.E s₀) t₁) y ∧ x ≠ y ∧
              ε * Θ x < ε * Θ (BiSusp.mk (Δ.E s₀) t₁) ∧
              ε * Θ (BiSusp.mk (Δ.E s₀) t₁) < ε * Θ y) ∧
            ∃ t₀ > 0, ∀ t t' : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) → (t : ℝ) < t₀ →
              0 < (t' : ℝ) → (t' : ℝ) < t₀ → ε * Θ (BiSusp.mk σm t) < ε * Θ C.apexNorth ∧
                ε * Θ C.apexNorth < ε * Θ (BiSusp.mk σp t')) := by
  have hp := SingularHSStructure.isoBasePt_mem
  obtain ⟨⟨L, tL, C, θ, E, D, g, hpt, hθ, hC, hfix, -, hpos⟩,
    ⟨L', tL', C', θ', E', D', g', hpt', hθ', hC', hfix', -, hneg⟩⟩ :=
    exists_spacelike_degree_two_mul hp (k := 1) le_rfl
  have hreg : ∀ q : HS 2, q ∈ HS.piece 2 .deSitter →
      HS.region q ≠ .hypPlus ∧ HS.region q ≠ .hypMinus := fun q hq => by
    rw [HS.region_eq_of_mem hq]; exact ⟨by decide, by decide⟩
  have hd : C.linkType.degree = 2 :=
    hC.linkType_degree hθ (k := 2) (by norm_num) hfix (by norm_num) (hreg _ (hpt ▸ hp))
  have hd' : C'.linkType.degree = 2 :=
    hC'.linkType_degree hθ' (k := 2) (by norm_num) hfix' (by norm_num) (hreg _ (hpt' ▸ hp))
  rw [Nat.cast_one, mul_one] at hC hC'
  refine ⟨⟨L, tL, C, hpt, hpos, hd, fun Δ ε hε => ?_⟩,
    ⟨L', tL', C', hpt', hneg, hd', fun Δ ε hε => ?_⟩⟩
  · obtain ⟨σf, σp, hf, hpp, hne, -⟩ := Δ.apexClass_of_degree_two hC hfix (hpt ▸ hp) hε
    exact ⟨σf, σp, hne, hf, hpp, apexOrientation_of_fibres (hpt ▸ hp) hd Δ hε hf hpp⟩
  · obtain ⟨σf, σp, hf, hpp, hne, -⟩ := Δ.apexClass_of_degree_two hC' hfix' (hpt' ▸ hp) hε
    exact ⟨σf, σp, hne, hf, hpp, apexOrientation_of_fibres (hpt' ▸ hp) hd' Δ hε hf hpp⟩

end Instances

end GX
