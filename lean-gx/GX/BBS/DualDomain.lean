import GX.BBS.AcausalSlice
import GX.BBS.AdSGeneralBTZ

/-!
# The domain dual to a compact set and its quotient (BBS § 7.3): `Ω = {x ∈ X₋₁ | B(x, λ) > 0 on Λ}` is open and invariant, `Γ` acts on it freely and properly discontinuously, and `Ω/Γ` is a Hausdorff singular AdS spacetime without singular point

Target `T-bbs-s7-pp-domain` (`roadmap/roadmap.toml`, kind `research`; route `papers/bbs/NOTES-3+1.md` N74 § 1,
step 3). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.3196–3217, before `bbsprop:pp` (l.3243). No label is
marked: this is the quotient `M`, not the singular lines added to it (SCOPE). 0 `sorry`, standard axioms only.

> In \cite{barbtz1,barbtz2, bks} it is proved that there exists a convex domain $\Omega$ in $\AdS_{3,+}$
> invariant under the action of $\pi_1(S)$ and the quotient $M=\Omega/\pi_1(\Sigma)$ is a strongly causal
> manifold homeomorphic to $S\times\mathbb R$. (l.3196–3199)
>
> One then defines $\Omega$ as the set of points whose dual plane is disjoint from $K$. (l.3217)

None of the works cited there is used. `B₋₁ = GX.kPolar (−1)`, `X₋₁ = GX.kModel (−1) 2`, `G₋₁ = GX.kGroup (−1) 2`.

## Main declarations

* **The data**, `GX.DualDomainData Γ`: `ρ : Γ → G₋₁`; a compact set `Λ ⊂ ℝ^{2,2}`, the elements of which every
  `ρ γ` takes to positive multiples of elements of `Λ`; for every `C`, finitely many `γ` with `‖ρ γ λ‖ ≤ C` for all
  `λ ∈ Λ`; no torsion in `Γ`.
* **The domain**, `GX.dualDomain Λ`, for any set `Λ`; open when `Λ` is compact (`GX.isOpen_dualDomain`);
  `GX.DualDomainData.Omega` is the same as an open set, `GX.DualDomainData.mem_Omega`. If `Λ` is not empty it does not
  contain both `x` and `−x` (`GX.neg_notMem_dualDomain`).
* **`GX.DualDomainData.printed`, the statement**: `Ω` is open and invariant; `Γ` acts on it by isomorphisms, freely,
  and properly discontinuously, in the sense of `GX.IsProperlyDiscontinuous` and on compact sets; `M = Ω/Γ`
  (`GX.DualDomainData.Space`) with the quotient structure (`GX.DualDomainData.str`) is Hausdorff, a singular AdS
  spacetime of record with empty singular set; `Ω → M` (`GX.DualDomainData.proj`) is a local isomorphism.
* **For the ends of `M`**: `GX.exists_mul_norm_le_kPolar`, if `y` is positive on `Λ` there is `δ > 0` with
  `δ ‖v‖ ≤ B₋₁(z, v)` for all `z` near `y` and all `v` in the convex cone of `Λ`; hence
  `GX.exists_le_kPolar_of_mem_hull`, `B₋₁(z, a) ≥ ε > 0` for the `a` of the cone that are in `X₋₁`; the cone is
  invariant (`GX.DualDomainData.map_mem_hull`). `GX.DualDomainData.finite_returns`: any `x ∈ X₋₁`, in `Ω` or not, and any
  `y ∈ Ω` have neighbourhoods `U`, `V` such that `γ U ∩ Ω` meets `V` for finitely many `γ` only.
  `GX.DualDomainData.exists_isIso_quadric`: `Ω → M` as local isomorphisms from open sets of the quadric;
  `GX.DualDomainData.proj_eq_proj_iff`: its fibres.
* **Instance**, every `ζ ≠ 0`: `GX.btzDualData_instance`. `Γ = ℤ` acting by `γ₀ = adsBTZGamma ζ`, `Λ` the two null
  vectors `(0, (1, ± e₂))`. Then `Ω = {|y₂| < t}`, and `M` is isomorphic to `E/⟨γ₀⟩` of record (`GX.adsBTZ`), the regular
  part of `ℬ`.
* **Torsion**: `GX.dualDomain_torsion`, a group of order 2 with every other hypothesis, the action of which on `Ω` has a
  fixed point.
* `GX.isTopologicalManifold_kModel`: `X₋₁` is a topological 3-manifold.

## Hypothesis checklist

| roadmap / N74 § 1 | here |
|---|---|
| `ρ : Γ → kGroup (−1) 2` | ✓ a homomorphism of groups; no topology on `Γ`; injectivity is not asked, it follows |
| `Λ` compact in `KAmb 2` | ✓ carried; nothing else is asked, not that `Λ` is null, nor that `B₋₁ ≥ 0` on it, nor that it spans, nor that it is not empty |
| each `ρ γ` takes `Λ` into the positive multiples of its elements | ✓ `map_mem` |
| for every `C` finitely many `γ` with `‖ρ γ λ‖ ≤ C` for all `λ ∈ Λ` | ✓ `finite_bounded`; the norm is that of the product `ℝ × (ℝ × ℝ²)`, any other gives the same condition |
| `Γ` without torsion | ✓ `torsionFree`: an element of finite order is `1`. Used for freeness only (`GX.dualDomain_finite_returns` has no such hypothesis), and needed for it (`dualDomain_torsion`) |
| l.3217: « whose dual plane is disjoint from `K` » | ⚠ reading: `B₋₁(x, λ) > 0` for every `λ ∈ Λ`, in the quadric; see SCOPE (a) |

Limit cases. If `Λ` is empty then `Ω = X₋₁`, and the finiteness condition says that `Γ` is finite, so trivial. If `0 ∈ Λ`, or
if `Λ` is not empty and some `ρ γ = −id`, then `Ω` is empty and the statement is void. The instance has `Ω ≠ ∅`.

## SCOPE (disclosed)

* **(a) `Ω` of l.3217.** `Λ` stands for a compact set of null vectors over the limit set, on which `B₋₁ ≥ 0`: the signs for
  which the hull `K ⊃ Λ` is in `AdS_{3,+} ∪ Λ` (l.3212). A point `x` of the quadric has its dual plane disjoint from `K`
  iff `B₋₁(x, ·)` has one sign on `Λ`, `K` being the image of a convex cone; that is
  `x ∈ Ω` or `−x ∈ Ω`; so `Ω` maps bijectively to the domain of the text in `AdS_{3,+} = X₋₁/±1`. The injectivity is
  `GX.neg_notMem_dualDomain`; the rest is argued by hand, `K` and `AdS_{3,+}` are not in the file.
* **« convex » (l.3196) is not claimed, and `Ω` is not convex in the instance**: `(10, (1, (10, 0)))` and
  `(−10, (1, (10, 0)))` are in `Ω`, and neither of the two projective segments between their images is in the image of
  `Ω`: the middle of one is `(0, (1, (10, 0)))`, outside `AdS_{3,+}`; that of the other, from the first point to the
  opposite of the second, is `(10, 0)`, which is in neither of `Ω`, `−Ω`. For every `Ω` of `bbsprop:pp` with a boundary loop, and what
  holds instead: `GX.BBS.DualDomainCausal`.
* **(b) Not here**: that the holonomies of two hyperbolic metrics give such data (`T-bbs-s7-pp-holonomy`); that `Ω` is
  connected or, outside the instance, not empty; that `M` is strongly causal (l.3198), proved for the `M` of `bbsprop:pp` in
  `GX.BBS.DualDomainCausal`, and homeomorphic to `S × ℝ` (l.3199), which
  `bbsprop:pp` does not state; the rays, the singular lines and the separation conditions (`T-bbs-s7-pp-ends`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

open AcausalSlice AdSCover

/-! ## 1. The dual domain of a compact set, and positivity on its convex cone -/

/-- `B₋₁` as a continuous bilinear map. -/
def kPolarCLM : KAmb 2 →L[ℝ] KAmb 2 →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap (kPolarBil (-1) 2)

@[simp] theorem kPolarCLM_apply (p q : KAmb 2) : kPolarCLM p q = kPolar (-1) p q := rfl

/-- **The dual domain** `Ω = {x ∈ X₋₁ | B₋₁(x, λ) > 0 for every λ ∈ Λ}`. -/
def dualDomain (Λ : Set (KAmb 2)) : Set (kModel (-1) 2) :=
  {x | ∀ l ∈ Λ, 0 < kPolar (-1) (x : KAmb 2) l}

theorem mem_dualDomain {Λ : Set (KAmb 2)} {x : kModel (-1) 2} :
    x ∈ dualDomain Λ ↔ ∀ l ∈ Λ, 0 < kPolar (-1) (x : KAmb 2) l := Iff.rfl

/-- **Positivity, uniform near a point**: `Λ` compact, `y` any point of `ℝ^{2,2}` that is positive on `Λ`;
there is `δ > 0` with `δ ‖v‖ ≤ B₋₁(z, v)` for `z` near `y` and `v` in the convex cone generated by `Λ`. -/
theorem exists_mul_norm_le_kPolar {Λ : Set (KAmb 2)} (hΛ : IsCompact Λ) {y : KAmb 2}
    (hy : ∀ l ∈ Λ, 0 < kPolar (-1) y l) :
    ∃ δ > 0, ∀ᶠ z in 𝓝 y, ∀ v ∈ PointedCone.hull ℝ Λ, δ * ‖v‖ ≤ kPolar (-1) z v := by
  obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, ∀ᶠ z in 𝓝 y, ∀ l ∈ Λ, δ * ‖l‖ ≤ kPolar (-1) z l := by
    rcases Λ.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨M, hM⟩ := hΛ.isBounded.exists_norm_le
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hne.some_mem)
    obtain ⟨l0, hl0, hmin⟩ := hΛ.exists_isMinOn hne (kPolarCLM y).continuous.continuousOn
    set m := kPolarCLM y l0
    have hm : 0 < m := hy l0 hl0
    refine ⟨m / (2 * (M + 1)), by positivity, ?_⟩
    have h0 : ∀ᶠ z in 𝓝 y, ‖kPolarCLM z - kPolarCLM y‖ < m / (2 * (M + 1)) := by
      have hc : Tendsto (fun z => ‖kPolarCLM z - kPolarCLM y‖) (𝓝 y) (𝓝 0) := by
        have := ((kPolarCLM.continuous.tendsto y).sub_const (kPolarCLM y)).norm
        simpa using this
      exact hc.eventually_lt_const (by positivity)
    filter_upwards [h0] with z hz l hl
    have h1 : m ≤ kPolarCLM y l := hmin hl
    have h2 : |(kPolarCLM z - kPolarCLM y) l| ≤ ‖kPolarCLM z - kPolarCLM y‖ * ‖l‖ :=
      (kPolarCLM z - kPolarCLM y).le_opNorm l
    have h3 : kPolar (-1) z l = kPolarCLM y l + (kPolarCLM z - kPolarCLM y) l := by simp
    have h4 := neg_abs_le ((kPolarCLM z - kPolarCLM y) l)
    have h5 : ‖l‖ ≤ M := hM l hl
    have hd : 0 ≤ m / (2 * (M + 1)) := by positivity
    have h6 : m / (2 * (M + 1)) * (2 * (M + 1)) = m := by field_simp
    have h7 : ‖kPolarCLM z - kPolarCLM y‖ * ‖l‖ ≤ m / (2 * (M + 1)) * M :=
      mul_le_mul hz.le h5 (norm_nonneg _) hd
    have h8 : m / (2 * (M + 1)) * ‖l‖ ≤ m / (2 * (M + 1)) * M := mul_le_mul_of_nonneg_left h5 hd
    rw [h3]; nlinarith
  refine ⟨δ, hδ, h.mono fun z hz v hv => ?_⟩
  induction hv using Submodule.span_induction with
  | mem v hv => exact hz v hv
  | zero => rw [norm_zero, mul_zero, ← kPolarCLM_apply, map_zero]
  | add v w _ _ h1 h2 =>
    have := mul_le_mul_of_nonneg_left (norm_add_le v w) hδ.le
    rw [← kPolarCLM_apply] at h1 h2 ⊢
    rw [map_add]; linarith
  | smul c v _ h1 =>
    rw [← kPolarCLM_apply] at h1 ⊢
    change δ * ‖(c : ℝ) • v‖ ≤ kPolarCLM z ((c : ℝ) • v)
    rw [norm_smul, map_smul, Real.norm_of_nonneg c.2, smul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 c.2

/-- **The points of `X₋₁` in the cone of `Λ` stay away from the boundary**: near a point `y` positive on `Λ`,
`B₋₁(z, a) ≥ ε > 0` for every `a` of the convex cone with `F₋₁(a) = 1`. So `z → y ∈ Ω` and `B₋₁(z, a) → 0` are
incompatible. -/
theorem exists_le_kPolar_of_mem_hull {Λ : Set (KAmb 2)} (hΛ : IsCompact Λ) {y : KAmb 2}
    (hy : ∀ l ∈ Λ, 0 < kPolar (-1) y l) :
    ∃ ε > 0, ∀ᶠ z in 𝓝 y, ∀ a ∈ PointedCone.hull ℝ Λ, a ∈ kModel (-1) 2 → ε ≤ kPolar (-1) z a := by
  obtain ⟨δ, hδ, h⟩ := exists_mul_norm_le_kPolar hΛ hy
  set K := ‖kPolarCLM‖ + 1
  have hK : 1 ≤ K := by simp only [K]; linarith [norm_nonneg kPolarCLM]
  refine ⟨δ * K⁻¹, by positivity, h.mono fun z hz a ha haX =>
    (mul_le_mul_of_nonneg_left ?_ hδ.le).trans (hz a ha)⟩
  have h1 : (1 : ℝ) ≤ K * ‖a‖ * ‖a‖ := by
    have e : kPolarCLM a a = 1 := by
      refine Eq.trans ?_ (haX : kForm (-1) a = 1)
      rw [kPolarCLM_apply]
      simp only [kPolar, kForm, Causal.Flat.minkQ_eq_minkB]; ring
    have h2 := (le_abs_self _).trans (kPolarCLM.le_opNorm₂ a a)
    rw [e] at h2
    have : ‖kPolarCLM‖ * ‖a‖ * ‖a‖ ≤ K * ‖a‖ * ‖a‖ := by
      simp only [K]; nlinarith [norm_nonneg a, mul_nonneg (norm_nonneg a) (norm_nonneg a)]
    linarith
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  by_contra hc
  have hc := not_le.1 hc
  have h3 : ‖a‖ ≤ K * ‖a‖ := by nlinarith [norm_nonneg a]
  nlinarith [norm_nonneg a]

/-- `Ω` is open, `Λ` being compact. -/
theorem isOpen_dualDomain {Λ : Set (KAmb 2)} (hΛ : IsCompact Λ) : IsOpen (dualDomain Λ) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨δ, hδ, h⟩ := exists_mul_norm_le_kPolar hΛ hx
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with z hz l hl
  refine lt_of_lt_of_le (mul_pos hδ (norm_pos_iff.2 ?_)) (hz l (PointedCone.subset_hull hl))
  rintro rfl
  have := hx _ hl
  rw [← kPolarCLM_apply, map_zero] at this
  exact lt_irrefl _ this

/-- `Ω` has at most one of `x`, `−x`, `Λ` being non-empty: it maps injectively to `X₋₁/±1`. -/
theorem neg_notMem_dualDomain {Λ : Set (KAmb 2)} (hne : Λ.Nonempty) {x y : kModel (-1) 2}
    (hx : x ∈ dualDomain Λ) (hxy : (y : KAmb 2) = -(x : KAmb 2)) : y ∉ dualDomain Λ := by
  intro hy
  obtain ⟨l, hl⟩ := hne
  have h1 := hx l hl
  have h2 := hy l hl
  rw [hxy, ← kPolarCLM_apply, map_neg, neg_apply, kPolarCLM_apply] at h2
  linarith

/-! ## 2. The data `(ρ, Λ)`, and finitely many returns -/

/-- **The data**: a group `Γ` without torsion, no topology on it, `ρ : Γ → G₋₁`, and a compact `Λ ⊂ ℝ^{2,2}`,
the elements of which every `ρ γ` takes to positive multiples of elements of `Λ`, such that for every `C` only
finitely many `γ` satisfy `‖ρ γ λ‖ ≤ C` for all `λ ∈ Λ`. -/
structure DualDomainData (Γ : Type*) [Group Γ] where
  /-- the action on `ℝ^{2,2}` -/
  ρ : Γ →* kGroup (-1) 2
  /-- the compact set -/
  Λ : Set (KAmb 2)
  isCompact : IsCompact Λ
  map_mem : ∀ γ, ∀ l ∈ Λ, ∃ c : ℝ, 0 < c ∧ ∃ m ∈ Λ, (ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l = c • m
  finite_bounded : ∀ C : ℝ, {γ | ∀ l ∈ Λ, ‖(ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l‖ ≤ C}.Finite
  torsionFree : ∀ γ : Γ, IsOfFinOrder γ → γ = 1

/-- **Finitely many returns** (`Γ` may have torsion): if `y` is positive on `Λ`, every point `x` of `ℝ^{2,2}`,
in `Ω` or not, has a neighbourhood `U`, and `y` a neighbourhood `V`, such that `ρ γ U` meets `V` for finitely
many `γ` only. -/
theorem dualDomain_finite_returns {Γ : Type*} [Group Γ] {ρ : Γ →* kGroup (-1) 2} {Λ : Set (KAmb 2)} (hΛ : IsCompact Λ)
    (hmap : ∀ γ, ∀ l ∈ Λ, ∃ c : ℝ, 0 < c ∧ ∃ m ∈ Λ, (ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l = c • m)
    (hfin : ∀ C : ℝ, {γ | ∀ l ∈ Λ, ‖(ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l‖ ≤ C}.Finite)
    (x : KAmb 2) {y : KAmb 2} (hy : ∀ l ∈ Λ, 0 < kPolar (-1) y l) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
      {γ | ∃ z ∈ U, (ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) z ∈ V}.Finite := by
  obtain ⟨δ, hδ, hV⟩ := exists_mul_norm_le_kPolar hΛ hy
  obtain ⟨M, hM⟩ := hΛ.isBounded.exists_norm_le
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, _, hV,
    (hfin (‖kPolarCLM‖ * (‖x‖ + 1) * M / δ)).subset ?_⟩
  rintro γ ⟨z, hz, hγz⟩ l hl
  rw [le_div_iff₀ hδ, mul_comm]
  obtain ⟨c, hc, m, hm, e⟩ := hmap γ l hl
  have h1 := hγz ((ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l) (by
    rw [e]; exact (PointedCone.hull ℝ Λ).smul_mem hc.le (PointedCone.subset_hull hm))
  rw [kPolar_kGroup, ← kPolarCLM_apply] at h1
  have h2 : ‖z‖ ≤ ‖x‖ + 1 := by
    have := norm_le_norm_add_norm_sub' z x
    have hz' : ‖z - x‖ < 1 := by rwa [← dist_eq_norm]
    linarith
  refine h1.trans (((le_abs_self _).trans (kPolarCLM.le_opNorm₂ z l)).trans ?_)
  have := hM l hl
  gcongr

namespace DualDomainData

variable {Γ : Type*} [Group Γ] (D : DualDomainData Γ)

/-- **`Ω`**, an open set of `X₋₁`. -/
def Omega : Opens (kModel (-1) 2) := ⟨dualDomain D.Λ, isOpen_dualDomain D.isCompact⟩

theorem mem_Omega {x : kModel (-1) 2} : x ∈ D.Omega ↔ ∀ l ∈ D.Λ, 0 < kPolar (-1) (x : KAmb 2) l := Iff.rfl

/-- `ρ γ` preserves the convex cone of `Λ`. -/
theorem map_mem_hull (γ : Γ) {v : KAmb 2} (hv : v ∈ PointedCone.hull ℝ D.Λ) :
    (D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) v ∈ PointedCone.hull ℝ D.Λ := by
  induction hv using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨c, hc, m, hm, e⟩ := D.map_mem γ l hl
    rw [e]
    exact (PointedCone.hull ℝ D.Λ).smul_mem hc.le (PointedCone.subset_hull hm)
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c v _ h1 =>
    change (D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((c : ℝ) • v) ∈ _
    rw [map_smul]
    exact (PointedCone.hull ℝ D.Λ).smul_mem c.2 h1

/-- **`Ω` is invariant.** -/
theorem smul_mem_Omega (γ : Γ) {x : kModel (-1) 2} (hx : x ∈ D.Omega) : D.ρ γ • x ∈ D.Omega := by
  intro l hl
  obtain ⟨c, hc, m, hm, e⟩ := D.map_mem γ⁻¹ l hl
  have h1 : (l : KAmb 2) = (D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (c • m) := by
    rw [← kGroup_inv_apply_eq_iff, ← map_inv]; exact e
  change 0 < kPolar (-1) ((D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) x) l
  rw [h1, kPolar_kGroup, ← kPolarCLM_apply, map_smul]
  exact mul_pos hc (hx m hm)

theorem smul_mem_Omega_iff (γ : Γ) {x : kModel (-1) 2} : D.ρ γ • x ∈ D.Omega ↔ x ∈ D.Omega := by
  refine ⟨fun h => ?_, D.smul_mem_Omega γ⟩
  have := D.smul_mem_Omega γ⁻¹ h
  rwa [map_inv, inv_smul_smul] at this

/-! ## 3. The action on `Ω`: isomorphisms, free, properly discontinuous -/

/-- **`Γ` acts on `Ω`** by `γ • x = ρ γ x`. -/
instance instMulAction : MulAction Γ D.Omega where
  smul γ x := ⟨D.ρ γ • x.1, D.smul_mem_Omega γ x.2⟩
  one_smul x := Subtype.ext (by change D.ρ 1 • x.1 = x.1; rw [map_one, one_smul])
  mul_smul a b x := Subtype.ext (by
    change D.ρ (a * b) • x.1 = D.ρ a • D.ρ b • x.1; rw [map_mul, mul_smul])

theorem coe_smul (γ : Γ) (x : D.Omega) : ((γ • x : D.Omega) : kModel (-1) 2) = D.ρ γ • x.1 := rfl

theorem coe_coe_smul (γ : Γ) (x : D.Omega) :
    (((γ • x : D.Omega) : kModel (-1) 2) : KAmb 2) = (D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) x.1 := rfl

instance instContinuousConstSMul : ContinuousConstSMul Γ D.Omega :=
  ⟨fun γ => ((continuous_const_smul (D.ρ γ)).comp continuous_subtype_val).subtype_mk _⟩

/-- **Finitely many returns in `Ω`**, for `x` any point of `X₋₁`, in `Ω` or not. -/
theorem finite_returns (x : kModel (-1) 2) (y : D.Omega) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, {γ : Γ | ∃ z : D.Omega, z.1 ∈ U ∧ γ • z ∈ V}.Finite := by
  obtain ⟨U, hU, V, hV, h⟩ := dualDomain_finite_returns D.isCompact D.map_mem D.finite_bounded x.1 y.2
  exact ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, _,
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hV,
    h.subset fun γ ⟨z, h1, h2⟩ => ⟨z.1.1, h1, h2⟩⟩

/-- **The action is free.** -/
theorem eq_one_of_smul_eq (γ : Γ) (x : D.Omega) (h : γ • x = x) : γ = 1 := by
  refine D.torsionFree γ (not_not.1 fun hf => ?_)
  have hinj := injective_pow_iff_not_isOfFinOrder.2 hf
  obtain ⟨U, hU, V, hV, hfin⟩ := D.finite_returns x.1 x
  have hp : ∀ n : ℕ, γ ^ n • x = x := fun n => by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, h, ih]
  refine Set.infinite_univ (hfin.preimage hinj.injOn |>.subset fun n _ => ?_)
  exact ⟨x, mem_of_mem_nhds hU, by rw [hp]; exact mem_of_mem_nhds hV⟩

instance : LocallyCompactSpace (kModel (-1) 2) := by
  have hc : Continuous (kForm (-1) : KAmb 2 → ℝ) := by
    unfold kForm Causal.Flat.minkQ; fun_prop
  have : IsClosed (kModel (-1) 2) := isClosed_eq hc continuous_const
  exact this.isClosedEmbedding_subtypeVal.locallyCompactSpace

instance : LocallyCompactSpace D.Omega := D.Omega.2.isOpenEmbedding_subtypeVal.locallyCompactSpace

/-- **Properly discontinuous, on compact sets** (mathlib's notion). -/
instance instProperlyDiscontinuousSMul : ProperlyDiscontinuousSMul Γ D.Omega where
  finite_disjoint_inter_image {K L} hK hL := by
    have key : {γ : Γ | ∃ p ∈ K ×ˢ L, γ • p.1 = p.2}.Finite := by
      refine (hK.prod hL).induction_on (p := fun S => {γ : Γ | ∃ p ∈ S, γ • p.1 = p.2}.Finite)
        (by simp) (fun s t hst ht => ht.subset fun γ ⟨p, hp, e⟩ => ⟨p, hst hp, e⟩)
        (fun s t hs ht => (hs.union ht).subset ?_) fun p _ => ?_
      · rintro γ ⟨p, hp | hp, e⟩
        exacts [Or.inl ⟨p, hp, e⟩, Or.inr ⟨p, hp, e⟩]
      · obtain ⟨U, hU, V, hV, h⟩ := D.finite_returns p.1.1 p.2
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds
          (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) hV), h.subset ?_⟩
        rintro γ ⟨q, ⟨h1, h2⟩, e⟩
        exact ⟨q.1, h1, by rw [e]; exact h2⟩
    refine key.subset fun γ hγ => ?_
    obtain ⟨_, ⟨z, hz, rfl⟩, hl⟩ := hγ
    exact ⟨(z, γ • z), ⟨hz, hl⟩, rfl⟩

/-- **The action on `Ω` is properly discontinuous**, in gx's sense (both halves). -/
theorem isProperlyDiscontinuous : IsProperlyDiscontinuous Γ D.Omega :=
  .of_properlyDiscontinuousSMul

/-- **The AdS structure of `Ω`**, that of the quadric. -/
def structureOmega : SingularKStructure (-1) D.Omega := adsQuadricStructure.restrictOpens D.Omega

@[simp] theorem structureOmega_sing : D.structureOmega.sing = ∅ := rfl

/-- **`Γ` acts on `Ω` by isomorphisms**: `γ` reads as `ρ γ`. -/
theorem isIso_smul (γ : Γ) :
    D.structureOmega.IsIso D.structureOmega
      (Homeomorph.smul γ : D.Omega ≃ₜ D.Omega).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => Iff.rfl, ?_⟩
  rintro x - - _ ⟨e, he, h1, rfl⟩ - _ ⟨e', he', h2, rfl⟩ -
  obtain rfl := mem_singleton_iff.1 he
  obtain rfl := mem_singleton_iff.1 he'
  exact ⟨D.ρ γ, .of_forall fun y => rfl⟩

/-- **The hypotheses of the quotient hold.** -/
theorem isQuotientAction : D.structureOmega.IsQuotientAction Γ :=
  ⟨D.isIso_smul, D.isProperlyDiscontinuous.exists_nhds, fun x _ γ h => D.eq_one_of_smul_eq γ x h⟩

/-! ## 4. The quotient `M = Ω/Γ` -/

/-- **`M = Ω/Γ`**. -/
abbrev Space : Type := Orbits Γ D.Omega

/-- The projection `Ω → M`. -/
abbrev proj : D.Omega → D.Space := orbitMk Γ

/-- **The structure of `M`**, the quotient structure. -/
def str : SingularKStructure (-1) D.Space := D.structureOmega.quotient Γ D.isQuotientAction

/-- **`M` has no singular point.** -/
@[simp] theorem str_sing : D.str.sing = ∅ := by simp [str]

/-- **`M` is Hausdorff.** -/
instance instT2Space : T2Space D.Space := D.isQuotientAction.t2Space D.isProperlyDiscontinuous

/-- Two points of `Ω` have the same image iff some `ρ γ` takes one to the other. -/
theorem proj_eq_proj_iff {x y : D.Omega} :
    D.proj x = D.proj y ↔ ∃ γ : Γ, (D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (x : kModel (-1) 2) = (y : kModel (-1) 2) :=
  ⟨fun h => (exists_smul_eq_of_orbitMk_eq h).imp fun _ h => congrArg (fun z : D.Omega => (z.1 : KAmb 2)) h,
    fun ⟨γ, h⟩ => by
      rw [← show γ • x = y from Subtype.ext (Subtype.ext h)]; exact (orbitMk_smul γ x).symm⟩

/-- **`Ω → M` is a local isomorphism.** -/
theorem exists_isIso_proj (x : D.Omega) :
    ∃ ψ : OpenPartialHomeomorph D.Omega D.Space, x ∈ ψ.source ∧ (ψ : D.Omega → D.Space) = D.proj ∧
      D.structureOmega.IsIso D.str ψ :=
  SingularChartStructure.exists_isIso_quotient_of_free D.isQuotientAction D.eq_one_of_smul_eq x

/-- **`Ω → M`, read in the quadric**: near every point of `Ω` an isomorphism from an open set of `X₋₁` contained
in `Ω` to an open set of `M`, equal to the projection. -/
theorem exists_isIso_quadric (x : D.Omega) :
    ∃ ψ : OpenPartialHomeomorph (kModel (-1) 2) D.Space, (x : kModel (-1) 2) ∈ ψ.source ∧
      ψ.source ⊆ D.Omega ∧ (∀ y : D.Omega, (y : kModel (-1) 2) ∈ ψ.source → ψ y = D.proj y) ∧
      adsQuadricStructure.IsIso D.str ψ := by
  obtain ⟨ψ, hx, hψ, hi⟩ := D.exists_isIso_proj x
  have hne : Nonempty D.Omega := ⟨x⟩
  set φ := D.Omega.openPartialHomeomorphSubtypeCoe hne with hφ
  have hφc : (φ : D.Omega → kModel (-1) 2) = Subtype.val := D.Omega.openPartialHomeomorphSubtypeCoe_coe hne
  have hφs : φ.source = univ := D.Omega.openPartialHomeomorphSubtypeCoe_source hne
  have hφt : φ.target = D.Omega := D.Omega.openPartialHomeomorphSubtypeCoe_target hne
  have hinv : ∀ y : D.Omega, φ.symm (y : kModel (-1) 2) = y := fun y => by
    have := φ.left_inv (x := y) (by rw [hφs]; trivial)
    rwa [hφc] at this
  refine ⟨φ.symm.trans ψ, ?_, ?_, fun y _ => ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hφt]
    exact ⟨x.2, by rw [mem_preimage, hinv]; exact hx⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hφt]
    exact inter_subset_left
  · rw [OpenPartialHomeomorph.trans_apply, hinv, hψ]
  · exact SingularChartStructure.IsIso.trans
      (SingularChartStructure.IsIso.symm (adsQuadricStructure.isIso_restrictOpens_incl D.Omega hne)) hi

end DualDomainData

/-- `X₋₁` is a topological 3-manifold. -/
theorem isTopologicalManifold_kModel : IsTopologicalManifold 3 (kModel (-1) 2) := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := surjective_adsCover x
  obtain ⟨φ, hz, hφ⟩ := (isCoveringMap_adsCover (d := 2)).isLocalHomeomorph z
  obtain ⟨e, he⟩ := adsCover_isTopologicalManifold.exists_chart z
  refine ⟨φ.symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hφ]
  exact ⟨φ.map_source hz, by rw [mem_preimage, φ.left_inv hz]; exact he⟩

namespace DualDomainData

variable {Γ : Type*} [Group Γ] (D : DualDomainData Γ)

/-- **`M = Ω/Γ` is a singular AdS spacetime of record**, a Hausdorff 3-manifold; it has no singular point
(`str_sing`). -/
theorem isSingularAdSSpacetime : IsSingularAdSSpacetime D.Space D.str := by
  refine ⟨⟨inferInstance, fun q => ?_⟩, fun q hq => absurd hq (by simp)⟩
  induction q using Quotient.inductionOn with | h x => ?_
  obtain ⟨ψ, hx, -, h, -⟩ := D.exists_isIso_quadric x
  obtain ⟨e, he⟩ := isTopologicalManifold_kModel.exists_chart x
  refine ⟨ψ.symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  change D.proj x ∈ _
  rw [← h x hx]
  exact ⟨ψ.map_source hx, by rw [mem_preimage, ψ.left_inv hx]; exact he⟩

/-- **The statement of the target** (BBS § 7.3, l.3196–3217, for an abstract `Λ`): `Ω` is open and invariant;
`Γ` acts on it by isomorphisms, freely and properly discontinuously, both in gx's sense and on compact sets;
`M = Ω/Γ`, with the quotient structure, is a Hausdorff singular AdS spacetime without singular point; and
`Ω → M` is a local isomorphism, the fibres of which are the orbits. -/
theorem printed :
    (IsOpen (dualDomain D.Λ) ∧ (D.Omega : Set (kModel (-1) 2)) = dualDomain D.Λ ∧
      ∀ (γ : Γ), ∀ x ∈ dualDomain D.Λ, D.ρ γ • x ∈ dualDomain D.Λ) ∧
    ((∀ γ : Γ, D.structureOmega.IsIso D.structureOmega
        (Homeomorph.smul γ : D.Omega ≃ₜ D.Omega).toOpenPartialHomeomorph) ∧
      (∀ (γ : Γ) (x : D.Omega), γ • x = x → γ = 1) ∧
      IsProperlyDiscontinuous Γ D.Omega ∧
      ∀ K L : Set D.Omega, IsCompact K → IsCompact L → {γ : Γ | ((γ • ·) '' K ∩ L).Nonempty}.Finite) ∧
    (T2Space D.Space ∧ IsSingularAdSSpacetime D.Space D.str ∧ D.str.sing = ∅) ∧
    (∀ x : D.Omega, ∃ ψ : OpenPartialHomeomorph D.Omega D.Space, x ∈ ψ.source ∧
      (ψ : D.Omega → D.Space) = D.proj ∧ D.structureOmega.IsIso D.str ψ) ∧
    Function.Surjective D.proj ∧
    ∀ x y : D.Omega, D.proj x = D.proj y ↔ ∃ γ : Γ, γ • x = y :=
  ⟨⟨D.Omega.2, rfl, fun γ _ hx => D.smul_mem_Omega γ hx⟩,
    ⟨D.isIso_smul, D.eq_one_of_smul_eq, D.isProperlyDiscontinuous, fun _ _ hK hL =>
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hL⟩,
    ⟨inferInstance, D.isSingularAdSSpacetime, D.str_sing⟩, D.exists_isIso_proj, Quotient.mk_surjective,
    fun x _ => ⟨exists_smul_eq_of_orbitMk_eq, fun ⟨γ, h⟩ => h ▸ (orbitMk_smul γ x).symm⟩⟩

end DualDomainData

/-! ## 5. The instance: `Γ = ⟨γ₀⟩`, `Ω = {|y₂| < t}`, `M = E/⟨γ₀⟩` -/

/-- The null vector `(0, (1, s e₂))`, `s = ±1`: a fixed point at infinity of `γ₀ = adsBTZGamma ζ`. -/
def btzNull (s : ℝ) : KAmb 2 := (0, (1, s • eSp 1))

theorem kPolar_btzNull (x : KAmb 2) (s : ℝ) : kPolar (-1) x (btzNull s) = x.2.1 - s * x.2.2 1 := by
  simp [kPolar, btzNull, Causal.Flat.minkB, eSp, real_inner_smul_right, EuclideanSpace.inner_single_right]
  ring

theorem kForm_btzNull : kForm (-1) (btzNull 1) = 0 ∧ kForm (-1) (btzNull (-1)) = 0 := by
  constructor <;> simp [kForm, btzNull, Causal.Flat.minkQ, eSp]

theorem adsBTZGamma_btzNull (η : ℝ) :
    (adsBTZGamma η : KAmb 2 ≃ₗ[ℝ] KAmb 2) (btzNull 1) = Real.exp η • btzNull 1 ∧
      (adsBTZGamma η : KAmb 2 ≃ₗ[ℝ] KAmb 2) (btzNull (-1)) = Real.exp (-η) • btzNull (-1) := by
  have e1 := Real.cosh_add_sinh η
  have e2 := Real.cosh_sub_sinh η
  constructor <;> rw [adsBTZGamma_apply] <;>
    refine Prod.ext (by simp [btzNull]) (Prod.ext (by simp [btzNull, eSp] <;> linarith) ?_) <;>
    ext i <;> fin_cases i <;> simp [btzNull, eSp] <;> linarith

theorem one_le_norm_btzNull (s : ℝ) : 1 ≤ ‖btzNull s‖ := by
  have h1 := norm_fst_le (btzNull s).2
  have h2 := norm_snd_le (btzNull s)
  have : ‖(btzNull s).2.1‖ = 1 := by simp [btzNull]
  linarith

theorem dualDomain_btzNull :
    dualDomain {btzNull 1, btzNull (-1)} = {q : kModel (-1) 2 | |(q : KAmb 2).2.2 1| < (q : KAmb 2).2.1} := by
  ext q
  simp only [mem_dualDomain, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, kPolar_btzNull,
    mem_setOf_eq, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The data of the static BTZ black hole**: `Γ = ℤ`, `ρ n = γ₀ⁿ`, `Λ` the two null directions `(0, (1, ± e₂))`
of `γ₀ = adsBTZGamma ζ`, `ζ ≠ 0`. -/
def btzDualData {ζ : ℝ} (hζ : ζ ≠ 0) : DualDomainData (Multiplicative ℤ) where
  ρ := zpowersHom _ (adsBTZGamma ζ)
  Λ := {btzNull 1, btzNull (-1)}
  isCompact := (Set.toFinite _).isCompact
  map_mem n l hl := by
    rw [zpowersHom_apply, adsBTZGamma_zpow]
    obtain ⟨h1, h2⟩ := adsBTZGamma_btzNull (n.toAdd * ζ)
    rcases hl with rfl | rfl
    exacts [⟨_, Real.exp_pos _, _, Or.inl rfl, h1⟩, ⟨_, Real.exp_pos _, _, Or.inr rfl, h2⟩]
  finite_bounded C := by
    refine ((Set.finite_Icc (-⌈|ζ|⁻¹ * C⌉) ⌈|ζ|⁻¹ * C⌉).preimage Multiplicative.toAdd.injective.injOn).subset
      fun n hn => ?_
    have h1 := hn _ (Or.inl rfl)
    have h2 := hn _ (Or.inr rfl)
    rw [zpowersHom_apply, adsBTZGamma_zpow] at h1 h2
    rw [(adsBTZGamma_btzNull _).1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    rw [(adsBTZGamma_btzNull _).2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    have e1 := Real.add_one_le_exp (n.toAdd * ζ)
    have e2 := Real.add_one_le_exp (-(n.toAdd * ζ))
    have k1 : Real.exp (n.toAdd * ζ) ≤ C :=
      (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_norm_btzNull 1)).trans h1
    have k2 : Real.exp (-(n.toAdd * ζ)) ≤ C :=
      (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_norm_btzNull (-1))).trans h2
    have h3 : |(n.toAdd : ℝ)| ≤ |ζ|⁻¹ * C := by
      rw [inv_mul_eq_div, le_div_iff₀ (abs_pos.2 hζ), ← abs_mul]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h4 : |n.toAdd| ≤ ⌈|ζ|⁻¹ * C⌉ := by
      have := h3.trans (Int.le_ceil _)
      exact_mod_cast this
    exact abs_le.1 h4
  torsionFree n hn := by
    by_contra h
    exact (injective_pow_iff_not_isOfFinOrder.1 fun a b hab => by
      have h1 := congrArg Multiplicative.toAdd hab
      simp only [toAdd_pow, nsmul_eq_mul] at h1
      have h0 : n.toAdd ≠ 0 := fun h' => h (toAdd_eq_zero.1 h')
      exact_mod_cast mul_right_cancel₀ h0 h1) hn

/-- `Ω` is `{|y₂| < t}`, the image of `E` in the quadric. -/
theorem btzDualData_Omega {ζ : ℝ} (hζ : ζ ≠ 0) : ((btzDualData hζ).Omega : Set (kModel (-1) 2)) =
    {q : kModel (-1) 2 | |(q : KAmb 2).2.2 1| < (q : KAmb 2).2.1} := dualDomain_btzNull

/-- `E ≃ₜ Ω`, by the covering map. -/
def btzDomainHomeo {ζ : ℝ} (hζ : ζ ≠ 0) : AdSBTZDomain ζ ≃ₜ (btzDualData hζ).Omega := by
  have hm : ∀ w : AdSBTZDomain ζ, adsCover w.pt ∈ (btzDualData hζ).Omega := fun w => by
    rw [← SetLike.mem_coe, btzDualData_Omega, ← image_adsCover_adsGeodDomain]
    exact mem_image_of_mem _ w.pt_mem
  have ho : IsOpenMap fun w : AdSBTZDomain ζ => (⟨adsCover w.pt, hm w⟩ : (btzDualData hζ).Omega) :=
    fun U hU => by
      have h1 : IsOpen (AdSBTZDomain.pt '' U) := isOpen_adsGeodDomain.isOpenMap_subtype_val U hU
      have h2 := (isCoveringMap_adsCover (d := 2)).isLocalHomeomorph.isOpenMap _ h1
      convert h2.preimage continuous_subtype_val using 1
      ext q
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩; exact ⟨w, hw, Subtype.ext h⟩
  refine (Equiv.ofBijective _ ⟨fun v w h => ?_, fun q => ?_⟩).toHomeomorphOfContinuousOpen
    ((continuous_adsCover.comp AdSBTZDomain.continuous_pt).subtype_mk hm) ho
  · exact AdSBTZDomain.ext (injOn_adsCover_adsGeodDomain v.pt_mem w.pt_mem (congrArg Subtype.val h))
  · have hq : (q : kModel (-1) 2) ∈ adsCover '' adsGeodDomain := by
      rw [image_adsCover_adsGeodDomain, ← btzDualData_Omega hζ]; exact q.2
    obtain ⟨w, hw, h⟩ := hq
    exact ⟨AdSBTZDomain.mk w hw, Subtype.ext h⟩

theorem coe_btzDomainHomeo {ζ : ℝ} (hζ : ζ ≠ 0) (w : AdSBTZDomain ζ) :
    (btzDomainHomeo hζ w : kModel (-1) 2) = adsCover w.pt := rfl

theorem btzDomainHomeo_smul {ζ : ℝ} (hζ : ζ ≠ 0) (n : Multiplicative ℤ) (w : AdSBTZDomain ζ) :
    btzDomainHomeo hζ (n • w) = n • btzDomainHomeo hζ w :=
  Subtype.ext (adsCover_pt_smul n w)

theorem isIso_btzDomainHomeo {ζ : ℝ} (hζ : ζ ≠ 0) :
    (adsBTZStructure ζ).IsIso (btzDualData hζ).structureOmega
      (btzDomainHomeo hζ).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => Iff.rfl, fun x _ _ e he hxe e' he' _ => ?_⟩
  obtain ⟨f, hf, h, rfl⟩ := he
  obtain ⟨f', hf', h', rfl⟩ := he'
  obtain rfl := mem_singleton_iff.1 hf'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hxe
  change x.pt ∈ f.source at hxe
  have hf1 : f ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hf
  obtain ⟨g, hg⟩ := hf1 x.pt hxe
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg
  exact ⟨g, AdSBTZDomain.continuous_pt.continuousAt.eventually hg⟩

/-- **Instance**, every `ζ ≠ 0`: all the hypotheses hold for `Γ = ⟨γ₀⟩ ≅ ℤ` and the two null directions of `γ₀`;
`Ω = {|y₂| < t}` is not empty; and `M = Ω/Γ` is `E/⟨γ₀⟩` of record (`GX.adsBTZ`), the regular part of `ℬ`, by
the isomorphism induced by the covering map. -/
theorem btzDualData_instance {ζ : ℝ} (hζ : ζ ≠ 0) :
    ((btzDualData hζ).Omega : Set (kModel (-1) 2)) = {q : kModel (-1) 2 | |(q : KAmb 2).2.2 1| < (q : KAmb 2).2.1} ∧
    Nonempty (btzDualData hζ).Omega ∧
    ∃ F : Orbits (Multiplicative ℤ) (AdSBTZDomain ζ) ≃ₜ (btzDualData hζ).Space,
      (∀ w, F (orbitMk _ w) = (btzDualData hζ).proj (btzDomainHomeo hζ w)) ∧
      (adsBTZ hζ).IsIso (btzDualData hζ).str F.toOpenPartialHomeomorph := by
  refine ⟨btzDualData_Omega hζ, ⟨btzDomainHomeo hζ (adsBTZBase ζ)⟩, orbitsHomeo (btzDomainHomeo_smul hζ),
    fun _ => rfl, SingularChartStructure.isIso_of_eventually_eq fun x _ => ?_⟩
  induction x using Quotient.inductionOn with | h w => ?_
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isIso_adsBTZ hζ w
  obtain ⟨χ, k1, k2, k3⟩ := (btzDualData hζ).exists_isIso_proj (btzDomainHomeo hζ w)
  exact SingularChartStructure.exists_isIso_eventually_eq_of_comp h1 (fun v _ => congrFun h2 v) h3
    (q := fun v => (btzDualData hζ).proj (btzDomainHomeo hζ v))
    (χ := (btzDomainHomeo hζ).toOpenPartialHomeomorph.trans χ)
    (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨trivial, k1⟩)
    (fun v _ => congrFun k2 (btzDomainHomeo hζ v)) ((isIso_btzDomainHomeo hζ).trans k3) fun _ => rfl

/-! ## 6. Torsion -/

/-- **« Without torsion » is needed**: `r = diag(1, 1, −1, −1)` has order 2, exchanges the two vectors of the
instance, and fixes the point `(0, (1, 0))` of `Ω`. The group `⟨r⟩` satisfies every other hypothesis, and its
action on `Ω` is not free. -/
theorem dualDomain_torsion : ∃ (r : kGroup (-1) 2) (Λ : Set (KAmb 2)) (x : kModel (-1) 2), IsCompact Λ ∧
    (∀ γ : Subgroup.zpowers r, ∀ l ∈ Λ, ∃ c : ℝ, 0 < c ∧ ∃ m ∈ Λ,
      ((Subgroup.zpowers r).subtype γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l = c • m) ∧
    (∀ C : ℝ, {γ : Subgroup.zpowers r | ∀ l ∈ Λ,
      ‖((Subgroup.zpowers r).subtype γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l‖ ≤ C}.Finite) ∧
    x ∈ dualDomain Λ ∧ r ≠ 1 ∧ r • x = x := by
  set r : kGroup (-1) 2 := kNegOne ⟨1, rfl⟩ * kRotElt Real.pi with hr
  have hap : ∀ q : KAmb 2, (r : KAmb 2 ≃ₗ[ℝ] KAmb 2) q = (q.1, (q.2.1, -q.2.2)) := fun q => by
    rw [hr, kGroup_mul_apply, kRotElt_apply]
    change -(_ : KAmb 2) = _
    simp
  have hnull : ∀ s, (r : KAmb 2 ≃ₗ[ℝ] KAmb 2) (btzNull s) = btzNull (-s) := fun s => by
    rw [hap]; simp [btzNull]
  have hx : ((0, (1, 0)) : KAmb 2) ∈ kModel (-1) 2 := by simp [kModel, kForm, Causal.Flat.minkQ]
  have hr2 : r ^ 2 = 1 := kGroup_ext fun q => by
    rw [pow_two, kGroup_mul_apply, hap, hap]; simp
  have hel : ∀ γ : Subgroup.zpowers r, (γ : kGroup (-1) 2) = 1 ∨ (γ : kGroup (-1) 2) = r := by
    rintro ⟨_, n, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · exact Or.inl (by simp [zpow_mul, hr2, zpow_ofNat])
    · exact Or.inr (by simp [zpow_add, zpow_mul, hr2, zpow_ofNat])
  have : Finite (Subgroup.zpowers r) :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, hr2⟩).finite_zpowers
  refine ⟨r, {btzNull 1, btzNull (-1)}, ⟨_, hx⟩, (Set.toFinite _).isCompact, fun γ l hl => ?_,
    fun C => Set.toFinite _, ?_, fun h => ?_, Subtype.ext ?_⟩
  · refine ⟨1, one_pos, ?_⟩
    rw [Subgroup.coe_subtype]
    rcases hel γ with h | h <;> rw [h]
    · exact ⟨l, hl, (one_smul _ _).symm⟩
    · rcases hl with rfl | rfl
      · exact ⟨_, Or.inr rfl, by rw [hnull, one_smul]⟩
      · exact ⟨_, Or.inl rfl, by rw [hnull, one_smul, neg_neg]⟩
  · rw [dualDomain_btzNull]; simp
  · have h1 := hnull 1
    rw [h] at h1
    have h2 := congrArg (fun q : KAmb 2 => q.2.2 1) h1
    simp [btzNull, eSp] at h2
    norm_num at h2
  · change (r : KAmb 2 ≃ₗ[ℝ] KAmb 2) (0, (1, 0)) = _
    rw [hap]; simp

end GX
