import GX.BBS.HSLeafEndsRegular

/-!
# The ends of the isotropic half-leaves near a light-like point of degree `≥ 1`

Research target `T-bbs-leaf-sink-lightlike` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 1,
second line of its table): « a point in a circle of photons » (l.2051) when that point is singular.
`papers/bbs/legacy/labeled/colI_v1.tex`. **No label is marked**: `bbscor:Lclosed` is about whole leaves of
a de Sitter region, this file about the half-leaves near one point (SCOPE (a)). 0 `sorry`, standard
axioms only.

> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> Moreover, if the $\alpha$-limit set (resp. $\omega$-limit set) is empty, the leaf accumulates in the past (resp. future)
> direction to a past (resp. future) boundary component of $T$ that is a point in a circle of photons,
> or a extreme BTZ-like singularity. (l.2048–2052)
>
> An adequate selection of this annulus ensures that the leaf space of each of these foliations
> is homeomorphic to the circle - actually, there is a natural identification
> between this leaf space and $C$: the map associating to a leaf its extremity. (l.1910–1912)

## Main declarations

`A` is a singular HS-structure on a Hausdorff `M`, `ε = ±1` the foliation, `C` a link of `x` at `p̄`,
`p = C.pt`, `σ + r n` the future `ε`-half-leaf of `σ ∈ dS²` (`isoCurve ε σ r`), `n` its end on `∂ℍ²₊`
(`isoField ε σ`).

* **The theorems** `future_sink`, `past_sink`. For `p ∈ ∂ℍ²₊` and `1 ≤ C.linkType.degree`: for every
  neighbourhood `V` of `x`, every regular de Sitter point `q` near `x` has its future half-leaf inside
  `V`, and it converges (`FutureEnd`) to a `z ∈ V` outside `A.regDeSitter`, which is `x` or a regular
  photon of `∂ℍ²₊(Σ)`. For `p ∈ ∂ℍ²₋` the same with the past half-leaves, `PastEnd` and `∂ℍ²₋(Σ)`.
* **Both alternatives occur** in every neighbourhood of `x` (`future_both`, `past_both`): a half-leaf that
  ends at `x`, and one that ends at a photon `z ≠ x`. In particular `x` is in the closure of
  `A.regDeSitter`, so the theorems are not empty.
* **Which one** (`exists_nhds_core`): for `q` near `x`, over `[E s₀, t₀]`, `σ = [cos t₀ p + sin t₀ w(s₀)]`, the end is
  `x` when `isoField ε σ = p`, and a regular photon when `isoField ε σ ≠ p`.
* **The proof.** (1) `dirOf_leaf_ne_neg`: along a future half-leaf, its end included, the direction at a
  light-like `p` is never opposite to the initial one (else some `a σ + b n`, `a > 0`, would be on `ℝp`,
  but its quadratic form is `a² Q(σ) > 0`: `tpMk_leaf_ne_zero`). (2) `exists_devHomeo`: in degree `≥ 1` the
  developing map lifts to a homeomorphism of `ℝ` onto `ℝP̃¹`; so the half-leaf lifts to the covering
  (`exists_cone_lift_vec`) with a direction within a half-turn of the initial one, hence in a compact
  interval that depends only on the interval of `s₀` (`exists_bounds`). (3) Over a compact interval « near
  `p` » bounds the height (`eventually_height_lt`) and conversely (`exists_height_of_nhds`); the
  half-leaf stays near `p` by `GX.LeafEndsRegular.eventually_isoCurve_mem`. (4) `ReadsLeaf.futureEnd`: a
  curve read in the charts as `σ + r n`, `r ≥ 0`, which converges to a point outside `A.regDeSitter`, is the
  future half-leaf of its origin. The past case is the antipodal structure (`antipodal_eq_neg`).
* **Instances**: `future_instance_lightlike`, `past_instance_lightlike` (the four types `.lightlike b c 2`)
  and `future_instance_regular`, `past_instance_regular` (`.trivialHolonomy 2`, the regular link), at the
  apex `p̄` of the suspension, both `ε`: all hypotheses, and the conclusions of both theorems.

## Hypothesis checklist

| roadmap (T-bbs-leaf-sink-lightlike) / l.2048–2052 | here |
|---|---|
| `A : SingularHSStructure M`, `M` Hausdorff | ✓ carried; compactness, connectedness and `IsSingularHSSurface` are not used |
| `x` with a link `C` at `p̄` | ✓ `A.IsApexLink x C`, one link |
| `C.pt ∈ ∂ℍ²₊` (`∂ℍ²₋` for the past) | ✓ carried |
| `1 ≤ C.linkType.degree` | ✓ carried; no upper bound, and both signs `c`. With `C.pt ∈ ∂ℍ²±` the types are `.lightlike b c k` and `.trivialHolonomy k`; `k` is then even, so `k ≥ 2` (`GX.GammaLinkCircle.HasType.degree_even`, `…trivialHolonomy_two_le`) |
| `ε² = 1`, every `V ∈ 𝓝 x`, `q ∈ A.regDeSitter` near `x` | ✓ carried |
| positive, causal (l.1862) | ⚠ weakened: not used |

## SCOPE (disclosed)

* **(a) Local statement.** It says nothing on a leaf that does not come near `x`. The passage from it to
  « a future half-leaf that accumulates at `x` converges to `x` » and « a past half-leaf does not
  accumulate at `x` » is not in this file: it is `futureEnd_of_sink`, `notMem_closure_past_of_sink` and
  their duals in `GX.BBS.HSLeafSink`, whose hypothesis is `future_sink`, resp. `past_sink`, without the
  last clause (`z = x` or a regular photon).
* **(b) Half-leaves of regular points**, as in `GX.BBS.HSLeafEndsRegular`: « accumulates » (l.2050) is read
  as `FutureEnd`, convergence of a parametrisation of the half-leaf by `[0, ∞[`.
* **(c) « A point in a circle of photons »**: the end is `x` or a regular photon. That it lies in a circle
  of photons, or in the frontier of a given region `T`, is not stated here.
* **(d) Not counted**: how many half-leaves end at `x`. The identification of l.1911–1912 is not claimed.
* **(e) Degree `0`** is not treated: `exists_devHomeo` needs the developing map onto. Over `∂ℍ²±` it means
  the cuspidal points, which have no de Sitter point near them (`GX.PhotonSides.cuspidal_puncturedIn`),
  and the extreme BTZ-like points (`GX.BBS.HSLeafSinkExtreme`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSLeafEndsRegular` and what it imports; lean-causal only through it (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular

namespace GX

namespace LeafSinkLight

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A curve read as a future half-leaf of `dS²` -/

section Reading

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {σ : HS 2}
  {c : ℝ → M} {z x : M}

/-- **`c : [0, ∞[ → M` is read in the charts as the future `ε`-half-leaf of `σ ∈ dS²`**: `c` is
continuous, and near every `r ≥ 0` one chart of `A` reads `c r′` as `g · [σ + r′ n]`. It differs from
`GX.LeafSink.IsLeafRay` (`GX.BBS.HSLeafSink`) in that injectivity is not asked, being proved for a curve that
converges outside `A.regDeSitter` (`ReadsLeaf.injOn`), and in that `c` follows the parameter `r` of the
half-leaf of one `σ`, where `IsLeafRay` allows any monotone parameter. -/
structure ReadsLeaf (A : SingularHSStructure M) (ε : ℝ) (σ : HS 2) (c : ℝ → M) : Prop where
  ds : σ ∈ HS.piece 2 .deSitter
  cont : ContinuousOn c (Ici 0)
  reads : ∀ r, 0 ≤ r → ∃ e ∈ A.atlas, ∃ g : Causal.Flat.lorentz 2, ∃ η > 0, ∀ r', 0 ≤ r' →
    |r' - r| < η → c r' ∈ e.source ∧ e (c r') = g • isoCurve ε σ r'

theorem ReadsLeaf.mem (hε : ε ^ 2 = 1) (h : ReadsLeaf A ε σ c) {r : ℝ} (hr : 0 ≤ r) :
    c r ∈ A.regDeSitter := by
  obtain ⟨e, he, g, η, hη, h1⟩ := h.reads r hr
  obtain ⟨h2, h3⟩ := h1 r hr (by simpa using hη)
  exact ⟨e, he, h2, by rw [h3]; exact (HS.smul_mem_piece_iff g).2 (isoCurve_mem_deSitter hε h.ds r)⟩

omit [TopologicalSpace M] in
/-- A relation which holds locally along `c`, in the order of the parameter, holds along `c`. -/
theorem rel_of_local {R : M → M → Prop} (htr : ∀ {x y z}, R x y → R y z → R x z)
    (hloc : ∀ r, 0 ≤ r → ∃ η > 0, ∀ r₁ r₂, 0 ≤ r₁ → |r₁ - r| < η → |r₂ - r| < η → r₁ ≤ r₂ →
      R (c r₁) (c r₂)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : R (c a) (c b) := by
  set S : Set ℝ := {t | ∀ u ∈ Icc a t, R (c a) (c u)} with hS
  have hcl : IsClosed (S ∩ Icc a b) := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htI : t ∈ Icc a b := isClosed_Icc.closure_subset_iff.2 inter_subset_right ht
    refine ⟨fun u hu => ?_, htI⟩
    obtain ⟨η, hη, h⟩ := hloc t (ha.trans htI.1)
    obtain ⟨t', ⟨ht'S, ht'I⟩, hd⟩ := Metric.mem_closure_iff.1 ht η hη
    rw [Real.dist_eq, abs_sub_comm] at hd
    rcases le_or_gt u t' with h1 | h1
    · exact ht'S u ⟨hu.1, h1⟩
    · have h2 := abs_lt.1 hd
      exact htr (ht'S t' ⟨ht'I.1, le_rfl⟩) (h t' u (ha.trans ht'I.1) hd
        (abs_lt.2 ⟨by linarith, by linarith [hu.2]⟩) h1.le)
  have haS : a ∈ S := fun u hu => by
    obtain ⟨η, hη, h⟩ := hloc a ha
    obtain rfl : u = a := le_antisymm hu.2 hu.1
    exact h u u ha (by simpa using hη) (by simpa using hη) le_rfl
  have hsub := hcl.Icc_subset_of_forall_exists_gt haS fun t ht y hy => by
    have ht0 : 0 ≤ t := ha.trans ht.2.1
    obtain ⟨η, hη, h⟩ := hloc t ht0
    have hy' : t < y := hy
    refine ⟨min y (t + η / 2), fun u hu => ?_, lt_min hy' (by linarith), min_le_left _ _⟩
    rcases le_or_gt u t with h1 | h1
    · exact ht.1 u ⟨hu.1, h1⟩
    · have h2 := hu.2.trans (min_le_right _ _)
      exact htr (ht.1 t ⟨ht.2.1, le_rfl⟩) (h t u ht0 (by simpa using hη)
        (abs_lt.2 ⟨by linarith, by linarith⟩) h1.le)
  exact hsub ⟨hab, le_rfl⟩ b ⟨hab, le_rfl⟩

theorem ReadsLeaf.mono (hε : ε ^ 2 = 1) (h : ReadsLeaf A ε σ c) {s s' : ℝ} (hs : 0 ≤ s)
    (hss : s ≤ s') : A.IsoFutLeafRel ε (c s) (c s') := by
  refine rel_of_local (R := A.IsoFutLeafRel ε) SingularHSStructure.isoFutLeafRel_trans
    (fun r hr => ?_) hs hss
  obtain ⟨e, he, g, η, hη, h1⟩ := h.reads r hr
  refine ⟨η, hη, fun r₁ r₂ h0 h₁ h₂ h₁₂ => Relation.TransGen.single ?_⟩
  have hin : ∀ t ∈ Icc r₁ r₂, 0 ≤ t ∧ |t - r| < η := fun t ht => by
    rw [abs_lt] at h₁ h₂ ⊢
    exact ⟨h0.trans ht.1, by linarith [ht.1], by linarith [ht.2]⟩
  exact SingularHSStructure.isoFutArc_of_param hε he g h.ds (φ := id) h₁₂
    (h.cont.mono fun t ht => (hin t ht).1) (fun t ht => (h1 t (hin t ht).1 (hin t ht).2).1)
    (fun t ht => (h1 t (hin t ht).1 (hin t ht).2).2) (monotone_id.monotoneOn _)

/-- From each of its points, `c` contains a standard arc of positive length. -/
theorem ReadsLeaf.exists_isoStdArc (hε : ε ^ 2 = 1) (h : ReadsLeaf A ε σ c) {r : ℝ} (hr : 0 ≤ r)
    {η : ℝ} (hη : 0 < η) : ∃ e τ L, 0 < L ∧ A.IsoStdArc ε e τ L ∧ e.symm (isoCurve ε τ 0) = c r ∧
      ∀ l ∈ Icc 0 L, e.symm (isoCurve ε τ l) ∈ c '' Icc r (r + η) := by
  obtain ⟨e, he, g, η', hη', h1⟩ := h.reads r hr
  set m := min (η' / 2) η with hm
  have hm0 : 0 < m := lt_min (by linarith) hη
  set f : ℝ → HS 2 := fun t => g • isoCurve ε σ (r + t) with hf
  have hfd : ∀ t, f t ∈ HS.piece 2 .deSitter := fun t =>
    (HS.smul_mem_piece_iff g).2 (isoCurve_mem_deSitter hε h.ds _)
  have hfc : Continuous f := (continuous_const_smul g).comp
    ((continuous_isoCurve hε h.ds).comp (continuous_const.add continuous_id))
  set τ := f 0 with hτ
  have hτd : τ ∈ HS.piece 2 .deSitter := hfd 0
  set ρ : ℝ → ℝ := fun t => isoParam τ (f t) with hρ
  have hρc : Continuous ρ := continuous_isoParam_uncurry.comp
    ((continuous_const (y := (⟨τ, hτd⟩ : HS.piece 2 .deSitter))).prodMk (hfc.subtype_mk hfd))
  have hσr := isoCurve_mem_deSitter hε h.ds (r + 0)
  have hread : ∀ t, isoCurve ε τ (ρ t) = f t := fun t => by
    refine isoCurve_isoParam hε hτd ?_
    rw [hτ, hf, ← smul_isoLeaf hε g hσr]
    refine mem_image_of_mem _ ?_
    rw [isoLeaf_eq_of_mem hε h.ds (isoCurve_mem_isoLeaf ε σ (r + 0))]
    exact isoCurve_mem_isoLeaf ε σ _
  have hρ0 : ρ 0 = 0 := isoCurve_injective hε hτd (by rw [hread, isoCurve_zero])
  have hL : 0 < ρ m := by
    have h2 : DSLe (isoCurve ε τ 0) (isoCurve ε τ (ρ m)) := by
      rw [← hρ0, hread, hread, hf, dsLe_smul_iff, dsLe_isoCurve_iff hε h.ds]; linarith
    refine lt_of_le_of_ne ((dsLe_isoCurve_iff hε hτd).1 h2) fun h3 => ?_
    have h4 : f 0 = f m := by rw [← hread, ← hread, hρ0, ← h3]
    have h5 := isoCurve_injective hε h.ds (MulAction.injective g h4)
    linarith
  have key : ∀ l ∈ Icc 0 (ρ m), ∃ t ∈ Icc 0 m, c (r + t) ∈ e.source ∧
      isoCurve ε τ l = e (c (r + t)) := fun l hl => by
    rw [← hρ0] at hl
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hm0.le hρc.continuousOn hl
    have h2 := h1 (r + t) (by linarith [ht.1]) (by
      rw [add_sub_cancel_left, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (η' / 2) η])
    exact ⟨t, ht, h2.1, by rw [hread, h2.2]⟩
  refine ⟨e, τ, ρ m, hL, ⟨he, hτd, hL.le, fun l hl => ?_⟩, ?_, fun l hl => ?_⟩
  · obtain ⟨t, -, h2, h3⟩ := key l hl
    rw [h3]; exact e.map_source h2
  · have h2 := h1 r hr (by simpa using hη')
    rw [isoCurve_zero, hτ, hf]
    simp only [add_zero]
    rw [← h2.2]; exact e.left_inv h2.1
  · obtain ⟨t, ht, h2, h3⟩ := key l hl
    rw [h3, e.left_inv h2]
    exact ⟨r + t, ⟨by linarith [ht.1], by linarith [ht.2, min_le_right (η' / 2) η]⟩, rfl⟩

theorem ReadsLeaf.mem_image_of_rel [T2Space M] (hε : ε ^ 2 = 1) (h : ReadsLeaf A ε σ c)
    (hz : Tendsto c atTop (𝓝 z)) (hzd : z ∉ A.regDeSitter) {s : ℝ} (hs : 0 ≤ s)
    (hx : A.IsoFutLeafRel ε (c s) x) : x ∈ c '' Ici s := by
  refine RightOpen.stable hε (K := c '' Ici s) ?_ ?_ (mem_image_of_mem _ self_mem_Ici) hx
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨e, τ, L, hL, hstd, h0, hin⟩ := h.exists_isoStdArc hε (hs.trans ht) one_pos
    exact ⟨e, τ, L, hL, hstd, h0, fun r hr =>
      image_mono (fun v hv => le_trans ht hv.1) (hin r hr)⟩
  · rintro u ⟨hu, hud⟩
    rcases closure_image_Ici_subset h.cont hz hs hu with rfl | h
    · exact absurd hud hzd
    · exact h

/-- Such a curve is injective when it converges outside the regular de Sitter part. -/
theorem ReadsLeaf.injOn [T2Space M] (hε : ε ^ 2 = 1) (h : ReadsLeaf A ε σ c)
    (hz : Tendsto c atTop (𝓝 z)) (hzd : z ∉ A.regDeSitter) : InjOn c (Ici 0) := by
  have key : ∀ s s', 0 ≤ s → s < s' → c s ≠ c s' := by
    intro s s' hs hss he
    have hcl : IsClosed (c '' Icc s s') :=
      (isCompact_Icc.image_of_continuousOn (h.cont.mono fun t ht => hs.trans ht.1)).isClosed
    have hRO : RightOpen A ε (c '' Icc s s') := by
      have hlt : ∀ t, s ≤ t → t < s' → ∃ e τ L, 0 < L ∧ A.IsoStdArc ε e τ L ∧
          e.symm (isoCurve ε τ 0) = c t ∧
            ∀ r ∈ Icc 0 L, e.symm (isoCurve ε τ r) ∈ c '' Icc s s' := fun t h1 h2 => by
        obtain ⟨e, τ, L, hL, hstd, h0, hin⟩ :=
          h.exists_isoStdArc hε (hs.trans h1) (sub_pos.2 h2)
        refine ⟨e, τ, L, hL, hstd, h0, fun r hr => image_mono (fun v hv => ?_) (hin r hr)⟩
        exact ⟨h1.trans hv.1, by linarith [hv.2]⟩
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.lt_or_eq with h | rfl
      · exact hlt t ht.1 h
      · rw [← he]; exact hlt s le_rfl hss
    have hin : ∀ t, s ≤ t → c t ∈ c '' Icc s s' := fun t ht =>
      hRO.stable hε (by rw [hcl.closure_eq]; exact inter_subset_left)
        ⟨s, ⟨le_rfl, hss.le⟩, rfl⟩ (h.mono hε hs ht)
    obtain ⟨t, ht, rfl⟩ := hcl.mem_of_tendsto hz (eventually_atTop.2 ⟨s, hin⟩)
    exact hzd (h.mem hε (hs.trans ht.1))
  intro s hs s' hs' he
  rcases lt_trichotomy s s' with h | h | h
  · exact absurd he (key s s' hs h)
  · exact h
  · exact absurd he.symm (key s' s hs' h)

/-- **Such a curve, if it converges to a point `z ∉ A.regDeSitter`, is the future half-leaf of its
origin.** -/
theorem ReadsLeaf.futureEnd [T2Space M] (hε : ε ^ 2 = 1) (h : ReadsLeaf A ε σ c)
    (hz : Tendsto c atTop (𝓝 z)) (hzd : z ∉ A.regDeSitter) :
    FutureEnd A ε (c 0) z ∧ {w | A.IsoFutLeafRel ε (c 0) w} = c '' Ici 0 := by
  have him : c '' Ici 0 = {w | A.IsoFutLeafRel ε (c 0) w} := by
    refine Subset.antisymm ?_ fun w hw => h.mem_image_of_rel hε hz hzd le_rfl hw
    rintro _ ⟨t, ht, rfl⟩
    exact h.mono hε le_rfl ht
  refine ⟨⟨c, h.cont, rfl, fun s hs s' hs' => ⟨fun hr => ?_, h.mono hε hs⟩, him, hz⟩, him.symm⟩
  obtain ⟨t, ht, he⟩ := h.mem_image_of_rel hε hz hzd hs hr
  rw [← h.injOn hε hz hzd (hs.trans ht) hs' he]
  exact ht

end Reading

/-! ## 2. Directions at `p` along a leaf -/

section Directions

variable {p : HS 2} {ε : ℝ} {σ : HS 2}

/-- No point `a σ + b n`, `a > 0`, is on the line `ℝp`, `p` light-like. -/
theorem tpMk_leaf_ne_zero (hp : Causal.Flat.minkQ (p : 𝕄) = 0) (hε : ε ^ 2 = 1)
    (hσ : σ ∈ HS.piece 2 .deSitter) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    tpMk p (a • (σ : 𝕄) + b • isoDir ε (σ : 𝕄)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (tpMk_eq_zero_iff p).1 h
  have hq := minkQ_pos_of_mem_deSitter hσ
  have h1 : a • (σ : 𝕄) + b • isoDir ε (σ : 𝕄) = a • ((σ : 𝕄) + (b / a) • isoDir ε (σ : 𝕄)) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne']
  have h2 := congrArg Causal.Flat.minkQ hk
  rw [h1, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, hp, mul_zero,
    minkQ_add_smul_of_isIsoNull (isIsoNull_isoDir hε hq)] at h2
  exact (mul_pos (pow_pos ha 2) hq).ne' h2

/-- **The direction at `p` turns by less than a half-turn along a future half-leaf, its end
included**: `a σ + b n` with `a, b ≥ 0` is never in the direction opposite to that of `σ`. -/
theorem dirOf_leaf_ne_neg (hp : Causal.Flat.minkQ (p : 𝕄) = 0) (hε : ε ^ 2 = 1)
    (hσ : σ ∈ HS.piece 2 .deSitter) {a b : ℝ} (ha : 0 ≤ a)
    (hne : tpMk p (a • (σ : 𝕄) + b • isoDir ε (σ : 𝕄)) ≠ 0) :
    dirOf p (a • (σ : 𝕄) + b • isoDir ε (σ : 𝕄)) ≠ -dirOf p (σ : 𝕄) := by
  have hσ0 : tpMk p (σ : 𝕄) ≠ 0 := by
    have := tpMk_leaf_ne_zero hp hε hσ one_pos 0
    rwa [one_smul, zero_smul, add_zero] at this
  intro h
  rw [← dirOf_neg p hσ0] at h
  obtain ⟨k, hk, h1⟩ := exists_pos_smul_of_dirOf_eq hne
    (by rw [tpMk_neg']; exact neg_ne_zero.2 hσ0) h
  obtain ⟨m, hm⟩ := (tpMk_eq_tpMk_iff p).1 h1
  refine tpMk_leaf_ne_zero hp hε hσ (add_pos_of_nonneg_of_pos ha hk) b
    ((tpMk_eq_zero_iff p).2 ⟨m, ?_⟩)
  rw [add_smul, add_right_comm, hm, smul_neg]
  abel

end Directions

/-! ## 3. Lifting a curve of `HS²` to the covering of `𝔢(L) ∖ {±p̄}` -/

section Lift

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **In degree `≥ 1` the developing map lifts to a homeomorphism of `ℝ` onto `ℝP̃¹`.** -/
theorem exists_devHomeo (Δ : C.DevData) (hk : 1 ≤ C.linkType.degree) :
    ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (H : ℝ ≃ₜ ℝ), ∀ s, linkCover C.pt θ (H s) = Δ.d s := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  rcases Δ.isLiftedDev_or hDc hD hf with h | h
  · obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ hk
    have hr := h.range_eq_univ (by omega) hg hfg
    exact ⟨θ, (StrictMono.orderIsoOfSurjective D h.2.2.1 (range_eq_univ.1 hr)).toHomeomorph, hD⟩
  · obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ hk
    have hr := h.range_eq_univ (by omega) hg hfg
    refine ⟨θ, (Homeomorph.neg ℝ).trans
      (StrictMono.orderIsoOfSurjective _ h.2.2.1 (range_eq_univ.1 hr)).toHomeomorph, fun s => ?_⟩
    show linkCover C.pt θ (D (- -s)) = _
    rw [neg_neg, hD]

/-- The parameters whose developed direction is within a half-turn of a compact interval lie in a
compact interval. -/
theorem exists_bounds (H : ℝ ≃ₜ ℝ) (a b : ℝ) : ∃ u v : ℝ, ∀ s₀ ∈ Icc a b, ∀ s,
    |H s - H s₀| < 1 → s ∈ Icc u v := by
  have hK : IsCompact (H.symm '' Metric.cthickening 1 (H '' Icc a b)) :=
    ((isCompact_Icc.image H.continuous).cthickening).image H.symm.continuous
  obtain ⟨u, hu⟩ := hK.bddBelow
  obtain ⟨v, hv⟩ := hK.bddAbove
  refine ⟨u, v, fun s₀ hs₀ s hs => ?_⟩
  have : s ∈ H.symm '' Metric.cthickening 1 (H '' Icc a b) :=
    ⟨H s, Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem H hs₀)
      (by rw [Real.dist_eq]; exact hs.le), H.symm_apply_apply s⟩
  exact ⟨hu this, hv this⟩

/-- **The lift.** `v : ℝ → ℝ^{1,2}` continuous, never on the line `ℝp`, whose direction at `p` is
never opposite to the one at `u = 0`, and `d(s₀)` the direction at `u = 0`: then
`[v u] = [cos T p + sin T w(S)]` with `S`, `T` continuous, `S 0 = s₀`, and the lifted direction stays
within a half-turn of that of `s₀`. -/
theorem exists_cone_lift_vec (Δ : C.DevData) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {H : ℝ ≃ₜ ℝ}
    (hH : ∀ s, linkCover C.pt θ (H s) = Δ.d s) {v : ℝ → 𝕄} (hv : Continuous v)
    (hne : ∀ u, tpMk C.pt (v u) ≠ 0) (hopp : ∀ u, dirOf C.pt (v u) ≠ -dirOf C.pt (v 0))
    (σ₀ : HS 2) {s₀ : ℝ} (h0 : Δ.d s₀ = dirOf C.pt (v 0)) :
    ∃ S T : ℝ → ℝ, Continuous S ∧ Continuous T ∧ (∀ u, 0 < T u ∧ T u < Real.pi) ∧ S 0 = s₀ ∧
      (∀ u, |H (S u) - H s₀| < 1) ∧
      ∀ u, arcPt C.pt (Δ.vlift (S u)) (T u) = rayNormalize σ₀ (v u) := by
  have hdc : Continuous fun u => dirOf C.pt (v u) :=
    (continuousOn_dirOf C.pt).comp_continuous hv hne
  obtain ⟨h, ⟨hh0, hh⟩, -⟩ := (isCoveringMap_linkCover C.pt θ).existsUnique_continuousMap_lifts
    ⟨_, hdc⟩ 0 (H s₀) (by rw [hH, h0]; rfl)
  have hlift : ∀ u, linkCover C.pt θ (h u) = dirOf C.pt (v u) := fun u => congrFun hh u
  have hbd : ∀ u, |h u - H s₀| < 1 := by
    intro u
    by_contra hcon
    push Not at hcon
    have hc : Continuous fun u => |h u - H s₀| := (h.continuous.sub continuous_const).abs
    obtain ⟨u', hu'⟩ : (1 : ℝ) ∈ range fun u => |h u - H s₀| :=
      mem_range_of_exists_le_of_exists_ge hc ⟨0, by simp [hh0]⟩ ⟨u, hcon⟩
    apply hopp u'
    rw [← hlift, ← hlift, hh0]
    rcases (abs_eq zero_le_one).1 hu' with h1 | h1
    · rw [show h u' = H s₀ + 1 by linarith, linkCover_add_one]
    · rw [show H s₀ = h u' + 1 by linarith, linkCover_add_one, neg_neg]
  set S : ℝ → ℝ := fun u => H.symm (h u) with hS
  have hSc : Continuous S := H.symm.continuous.comp h.continuous
  have hSd : ∀ u, Δ.d (S u) = dirOf C.pt (v u) := fun u => by
    rw [← hH, hS, ← hlift]; simp only [Homeomorph.apply_symm_apply]
  have hv0 : ∀ u, v u ≠ 0 := fun u h => hne u (by
    rw [h]; exact (tpMk_eq_zero_iff C.pt).2 ⟨0, (zero_smul _ _).symm⟩)
  set Y : ℝ → HS 2 := fun u => rayNormalize σ₀ (v u) with hY
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun u =>
    (continuousAt_rayNormalize σ₀ (hv0 u)).comp hv.continuousAt
  have hYv : ∀ u, (Y u : 𝕄) = ‖v u‖⁻¹ • v u := fun u => coe_rayNormalize _ (hv0 u)
  have hk : ∀ u, 0 < ‖v u‖⁻¹ := fun u => inv_pos.2 (norm_pos_iff.2 (hv0 u))
  have hYne : ∀ u, tpMk C.pt (Y u : 𝕄) ≠ 0 := fun u => by
    rw [hYv, tpMk_smul']; exact smul_ne_zero (hk u).ne' (hne u)
  have hYd : ∀ u, dirOf C.pt (Y u : 𝕄) = dirOf C.pt (Δ.vlift (S u)) := fun u => by
    rw [hYv, dirOf_smul_of_pos C.pt (hne u) (hk u), Δ.dirOf_vlift, hSd]
  refine ⟨S, fun u => arcAngle C.pt (Y u : 𝕄) (Δ.vlift (S u)), hSc, ?_,
    fun u => arcAngle_mem C.pt (hYne u) (Δ.tpMk_vlift_ne _), ?_, fun u => ?_,
    fun u => arcPt_arcAngle C.pt (hYne u) (Δ.tpMk_vlift_ne _) (hYd u)⟩
  · refine continuous_iff_continuousAt.2 fun u => ?_
    exact (continuousAt_arcAngle C.pt (hYne u) (Δ.tpMk_vlift_ne (S u))).comp
      (f := fun u => ((Y u : 𝕄), Δ.vlift (S u)))
      ((continuous_subtype_val.comp hYc).prodMk (Δ.continuous_vlift.comp hSc)).continuousAt
  · rw [hS]; simp only [hh0, Homeomorph.symm_apply_apply]
  · rw [hS]; simp only [Homeomorph.apply_symm_apply]; exact hbd u

/-- **Near `p` the height is small, uniformly over a compact set of directions.** -/
theorem eventually_height_lt (Δ : C.DevData) (u v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 C.pt, ∀ s ∈ Icc u v, ∀ t, 0 < t → t < Real.pi →
      arcPt C.pt (Δ.vlift s) t = y → t < δ := by
  have hc : Continuous fun q : ℝ × ℝ => arcPt C.pt (Δ.vlift q.1) q.2 :=
    continuous_iff_continuousAt.2 fun q =>
      (continuousAt_arcPt C.pt (Δ.tpMk_vlift_ne q.1) q.2).comp
        (f := fun q : ℝ × ℝ => (Δ.vlift q.1, q.2))
        ((Δ.continuous_vlift.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hK := ((isCompact_Icc (a := u) (b := v)).prod
    (isCompact_Icc (a := δ) (b := Real.pi))).image hc
  have hpK : C.pt ∉ (fun q : ℝ × ℝ => arcPt C.pt (Δ.vlift q.1) q.2) ''
      (Icc u v ×ˢ Icc δ Real.pi) := by
    rintro ⟨⟨s, t⟩, ⟨-, ht⟩, he⟩
    simp only at ht he
    rcases ht.2.lt_or_eq with h | h
    · exact tpMk_arcPt_ne_zero C.pt (Δ.tpMk_vlift_ne s) (hδ.trans_le ht.1) h
        (by rw [he]; exact tpMk_self C.pt)
    · rw [h, arcPt_pi] at he
      exact neg_ne_self_hs C.pt he
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with y hy s hs t ht0 htπ he
  by_contra hlt
  push Not at hlt
  exact hy ⟨(s, t), ⟨hs, hlt, htπ.le⟩, he⟩

/-- **Near `p̄` the developed point is near `p`, uniformly over a compact set of directions.** -/
theorem exists_height_of_nhds (Δ : C.DevData) (a b : ℝ) {W : Set (HS 2)} (hW : W ∈ 𝓝 C.pt) :
    ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t, 0 < t → t < δ → arcPt C.pt (Δ.vlift s) t ∈ W := by
  have h := tendsto_arcPt_of_bounded (p := C.pt) Δ.continuous_vlift Δ.tpMk_vlift_ne
    (l := 𝓟 (Icc a b) ×ˢ 𝓝 (0 : ℝ)) (S := Prod.fst) (T := Prod.snd) (a := a) (b := b)
    (tendsto_fst.eventually (eventually_principal.2 fun _ h => h)) tendsto_snd hW
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hQ
  refine ⟨δ, hδ, fun s hs t ht0 ht => hPQ (eventually_principal.1 hP s hs) (hball ?_)⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht

end Lift

/-! ## 4. The half-leaves near the apex -/

section Core

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x : M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The point `[E s, t]` of `𝔢(L)`, for every real `t` (clamped to `[0, π]`). -/
def conePt (Δ : C.DevData) (s t : ℝ) : BiSusp L :=
  BiSusp.mk (Δ.E s) (projIcc 0 Real.pi Real.pi_pos.le t)

theorem continuous_conePt (Δ : C.DevData) {S T : ℝ → ℝ} (hS : Continuous S) (hT : Continuous T) :
    Continuous fun r => conePt Δ (S r) (T r) :=
  BiSusp.continuous_mk'.comp ((Δ.periodic.isCoveringMap.continuous.comp hS).prodMk
    (continuous_projIcc.comp hT))

theorem coe_proj {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) :
    ((projIcc 0 Real.pi Real.pi_pos.le t : Icc (0 : ℝ) Real.pi) : ℝ) = t := by
  rw [projIcc_of_mem _ ⟨h0.le, hπ.le⟩]

theorem ht_conePt (Δ : C.DevData) (s : ℝ) {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) :
    BiSusp.ht (conePt Δ s t) = t := by rw [conePt, BiSusp.ht_mk, coe_proj h0 hπ]

theorem conePt_notMem_poles (Δ : C.DevData) (s : ℝ) {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) :
    conePt Δ s t ∉ BiSusp.poles L := by
  rw [BiSusp.notMem_poles_iff, ht_conePt Δ s h0 hπ]; exact ⟨h0, hπ⟩

/-- **One chart along a cone path**: through an HS-isomorphism `φ` of a neighbourhood of `x` into
`𝔢(L)`, the point of `M` over `[E(S r), T r]` is read near `r` as `g · [cos T p + sin T w(S)]`. -/
theorem exists_chart_path {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)}
    (hφ : A.IsIso Δ.suspStructure φ) {S T : ℝ → ℝ} (hS : Continuous S) (hT : Continuous T)
    (hT0 : ∀ r, 0 < T r ∧ T r < Real.pi) (htgt : ∀ r, conePt Δ (S r) (T r) ∈ φ.target) (r : ℝ) :
    ∃ e ∈ A.atlas, ∃ g : Causal.Flat.lorentz 2, ∃ η > 0, ∀ r', |r' - r| < η →
      φ.symm (conePt Δ (S r') (T r')) ∈ e.source ∧
        e (φ.symm (conePt Δ (S r') (T r'))) = g • arcPt C.pt (Δ.vlift (S r')) (T r') := by
  set c : ℝ → M := fun r => φ.symm (conePt Δ (S r) (T r)) with hc
  have hmc := continuous_conePt Δ hS hT
  have hcc : Continuous c := φ.symm.continuousOn.comp_continuous hmc htgt
  have hφc : ∀ r, φ (c r) = conePt Δ (S r) (T r) := fun r => φ.right_inv (htgt r)
  have hcs : ∀ r, c r ∈ φ.source := fun r => φ.map_target (htgt r)
  have hnp := conePt_notMem_poles Δ (S r) (hT0 r).1 (hT0 r).2
  have hns : c r ∉ A.sing := fun h => hnp (by
    have := (hφ.1 _ (hcs r)).2 h; rwa [hφc] at this)
  obtain ⟨e, he, hce⟩ := A.exists_chart hns
  obtain ⟨e', he', hce'⟩ := Δ.suspStructure.exists_chart hnp
  obtain ⟨g, hg⟩ := hφ.2 _ (hcs r) hns e he hce e' he' (by rw [hφc]; exact hce')
  obtain ⟨g', hg'⟩ := Δ.eventually_chart_lift' he' hS
    (τ := fun r => projIcc 0 Real.pi Real.pi_pos.le (T r)) (x₀ := r)
    (by rw [coe_proj (hT0 r).1 (hT0 r).2]; exact (hT0 r).1)
    (by rw [coe_proj (hT0 r).1 (hT0 r).2]; exact (hT0 r).2) hce'
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
    ((hcc.continuousAt.eventually (e.open_source.mem_nhds hce)).and
      ((hcc.continuousAt.eventually hg).and hg'))
  refine ⟨e, he, g⁻¹ * (g' : Causal.Flat.lorentz 2), η, hη, fun r' hr' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h (show dist r' r < η by rw [Real.dist_eq]; exact hr')
  refine ⟨h1, ?_⟩
  rw [coe_proj (hT0 r').1 (hT0 r').2] at h3
  rw [hφc] at h2
  rw [mul_smul, ← h3, eq_inv_smul_iff, ← h2]
  rfl

/-- The point of `M` over a regular point `[E s, t]` is read, up to `SO₀(1,2)`, as
`[cos t p + sin t w(s)]`: it is in the regular piece of that point. -/
theorem mem_regPiece_conePt {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)}
    (hφ : A.IsIso Δ.suspStructure φ) {s t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi)
    (htgt : conePt Δ s t ∈ φ.target) {P : HSPiece} :
    φ.symm (conePt Δ s t) ∈ A.regPiece P ↔ arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 P := by
  obtain ⟨e, he, g, η, hη, h⟩ := exists_chart_path hφ (S := fun _ => s) (T := fun _ => t)
    continuous_const continuous_const (fun _ => ⟨h0, hπ⟩) (fun _ => htgt) 0
  obtain ⟨h1, h2⟩ := h 0 (by simpa using hη)
  rw [A.mem_regPiece_iff_region he h1, h2, HS.region_smul, HS.mem_piece_iff_region]

/-- The points of `𝔢(L)` near `p̄`, read in `M`. -/
theorem tendsto_symm_conePt {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)}
    (hx : x ∈ φ.source) (h0 : BiSusp.ht (φ x) = 0) {S T : ℝ → ℝ}
    (hT0 : ∀ r, 0 < T r ∧ T r < Real.pi) (hT : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun r => φ.symm (conePt Δ (S r) (T r))) atTop (𝓝 x) := by
  haveI := C.nonempty
  have hN : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  have h1 : Tendsto (fun r => conePt Δ (S r) (T r)) atTop (𝓝 (φ x)) := by
    rw [hN]
    refine C.tendsto_apexNorth_of_ht (hT.congr fun r => ?_)
    rw [ht_conePt Δ _ (hT0 r).1 (hT0 r).2]
  have h2 := (φ.continuousAt_symm (φ.map_source hx)).tendsto.comp h1
  rwa [φ.left_inv hx] at h2

/-- **The half-leaves near a light-like apex of degree `≥ 1` over `∂ℍ²₊`, one origin at a time.** For
`V ∈ 𝓝 x` and a compact interval `[a, b]` of directions there is a neighbourhood `W` of `p = C.pt` such
that, if `σ = [cos t₀ p + sin t₀ w(s₀)] ∈ W ∩ dS²` with `s₀ ∈ [a, b]`, then the point `q` of `M` over
`[E s₀, t₀]` is in `V`, its future `ε`-half-leaf stays in `V` and converges: to `x` if the half-leaf of
`σ` in `dS²` ends at `p`, to a regular photon of `∂ℍ²₊(Σ)` otherwise. -/
theorem exists_nhds_core [T2Space M] (hε : ε ^ 2 = 1) {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hx : x ∈ φ.source) (hφ : A.IsIso Δ.suspStructure φ)
    (h0 : BiSusp.ht (φ x) = 0) (hp : C.pt ∈ HS.piece 2 .bdPlus) (hk : 1 ≤ C.linkType.degree)
    {V : Set M} (hV : V ∈ 𝓝 x) (a b : ℝ) :
    ∃ W ∈ 𝓝 C.pt, ∀ s₀ ∈ Icc a b, ∀ t₀, 0 < t₀ → t₀ < Real.pi →
      arcPt C.pt (Δ.vlift s₀) t₀ ∈ W → arcPt C.pt (Δ.vlift s₀) t₀ ∈ HS.piece 2 .deSitter →
      φ.symm (conePt Δ s₀ t₀) ∈ V ∧ φ.symm (conePt Δ s₀ t₀) ∈ A.regDeSitter ∧
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ FutureEnd A ε (φ.symm (conePt Δ s₀ t₀)) z ∧
        {w | A.IsoFutLeafRel ε (φ.symm (conePt Δ s₀ t₀)) w} ⊆ V ∧
        ((isoField ε (arcPt C.pt (Δ.vlift s₀) t₀) = C.pt ∧ z = x) ∨
          (isoField ε (arcPt C.pt (Δ.vlift s₀) t₀) ≠ C.pt ∧ z ∈ A.regPiece .bdPlus)) := by
  haveI := C.nonempty
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hp.1
  have hN : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  have hxs : x ∈ A.sing := (hφ.1 x hx).1 (by rw [hN]; exact Or.inl rfl)
  have hxd : x ∉ A.regDeSitter := fun h => (A.mem_regDeSitter_iff.1 h).1 hxs
  obtain ⟨θ, H, hH⟩ := exists_devHomeo Δ hk
  obtain ⟨u, v, huv⟩ := exists_bounds H a b
  obtain ⟨δ, hδ, hδπ, hsub⟩ := PhotonSides.exists_ht_subset C (U := φ '' (V ∩ φ.source)) (by
    rw [← hN]
    exact φ.image_mem_nhds hx (inter_mem hV (φ.open_source.mem_nhds hx)))
  -- a point of small height is in `φ.target` and is read in `V`
  have hlow : ∀ s t, 0 < t → t < Real.pi → t < δ →
      conePt Δ s t ∈ φ.target ∧ φ.symm (conePt Δ s t) ∈ V := fun s t ht0 htπ htδ => by
    obtain ⟨y, hy, he⟩ := hsub (show BiSusp.ht (conePt Δ s t) < δ by
      rw [ht_conePt Δ s ht0 htπ]; exact htδ)
    rw [← he, φ.left_inv hy.2]
    exact ⟨φ.map_source hy.2, hy.1⟩
  set W₁ : Set (HS 2) := {y | ∀ s ∈ Icc u v, ∀ t, 0 < t → t < Real.pi →
    arcPt C.pt (Δ.vlift s) t = y → t < δ} with hW₁
  refine ⟨_, eventually_isoCurve_mem hε hp (eventually_height_lt Δ u v hδ), ?_⟩
  intro s₀ hs₀ t₀ ht₀ ht₀π hσW hσ
  set σ := arcPt C.pt (Δ.vlift s₀) t₀ with hσdef
  obtain ⟨hcur, hend⟩ := hσW hσ
  have hcur' : ∀ r, 0 ≤ r → isoCurve ε σ r ∈ W₁ := hcur
  have hend' : isoField ε σ ∈ W₁ := hend
  have hn := coe_isoField' hε (mem_closedDS_of_mem_deSitter hσ)
  have hs₀d : Δ.d s₀ = dirOf C.pt (σ : 𝕄) := by
    rw [hσdef, dirOf_arcPt C.pt (Δ.tpMk_vlift_ne s₀) ht₀ ht₀π, Δ.dirOf_vlift]
  -- the common end: from a cone path along the half-leaf and its limit
  have hfin : ∀ S T : ℝ → ℝ, Continuous S → Continuous T → (∀ r, 0 < T r ∧ T r < Real.pi) →
      S 0 = s₀ → (∀ r, |H (S r) - H s₀| < 1) →
      (∀ r, 0 ≤ r → arcPt C.pt (Δ.vlift (S r)) (T r) = isoCurve ε σ r) →
      (∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) ∈ W₁) → ∀ z, z ∉ A.regDeSitter →
      Tendsto (fun r => φ.symm (conePt Δ (S r) (T r))) atTop (𝓝 z) →
      φ.symm (conePt Δ s₀ t₀) ∈ V ∧ φ.symm (conePt Δ s₀ t₀) ∈ A.regDeSitter ∧
        FutureEnd A ε (φ.symm (conePt Δ s₀ t₀)) z ∧
        {w | A.IsoFutLeafRel ε (φ.symm (conePt Δ s₀ t₀)) w} ⊆ V := by
    intro S T hSc hTc hT hS0 hSH hST hSW z hz hlim
    have hTδ : ∀ r, T r < δ := fun r =>
      hSW r (S r) (huv s₀ hs₀ _ (hSH r)) (T r) (hT r).1 (hT r).2 rfl
    have htgt := fun r => (hlow (S r) (T r) (hT r).1 (hT r).2 (hTδ r)).1
    have hT0 : T 0 = t₀ := by
      have h1 := hST 0 le_rfl
      rw [isoCurve_zero, hS0, hσdef] at h1
      rw [← arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s₀) (hT 0).1 (hT 0).2, h1,
        arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s₀) ht₀ ht₀π]
    have hread : ReadsLeaf A ε σ fun r => φ.symm (conePt Δ (S r) (T r)) := by
      refine ⟨hσ, (φ.symm.continuousOn.comp_continuous (continuous_conePt Δ hSc hTc)
        htgt).continuousOn, fun r _ => ?_⟩
      obtain ⟨e, he, g, η, hη, h⟩ := exists_chart_path hφ hSc hTc hT htgt r
      refine ⟨e, he, g, η, hη, fun r' hr' hd => ?_⟩
      rw [← hST r' hr']; exact h r' hd
    have h1 := hread.futureEnd hε hlim hz
    have h2 := hread.mem hε (le_refl 0)
    simp only [hS0, hT0] at h1 h2
    refine ⟨?_, h2, h1.1, ?_⟩
    · have := (hlow (S 0) (T 0) (hT 0).1 (hT 0).2 (hTδ 0)).2
      rwa [hS0, hT0] at this
    · rw [h1.2]
      rintro _ ⟨r, -, rfl⟩
      exact (hlow (S r) (T r) (hT r).1 (hT r).2 (hTδ r)).2
  by_cases hnp : isoField ε σ = C.pt
  · -- the half-leaf of `σ` ends at `p`
    obtain ⟨S, T, hSc, hTc, hT, hS0, hSH, hST⟩ := exists_cone_lift_vec Δ hH
      (v := fun r => (1 : ℝ) • (σ : 𝕄) + (max r 0) • isoDir ε (σ : 𝕄))
      (continuous_const.add ((continuous_id.max continuous_const).smul continuous_const))
      (fun r => tpMk_leaf_ne_zero hq hε hσ one_pos _)
      (fun r => by
        simp only [max_self, zero_smul, add_zero, one_smul]
        have := dirOf_leaf_ne_neg hq hε hσ zero_le_one
          (tpMk_leaf_ne_zero hq hε hσ one_pos (max r 0))
        rwa [one_smul] at this) σ (s₀ := s₀)
      (by simp only [max_self, zero_smul, add_zero, one_smul]; exact hs₀d)
    have hST' : ∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) = isoCurve ε σ (max r 0) := fun r => by
      rw [hST, one_smul]; rfl
    have hTlim : Tendsto T atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ρ hρ => ?_
      have hY := tendsto_isoCurve_atTop hε hσ
      rw [hnp] at hY
      filter_upwards [hY.eventually (eventually_height_lt Δ u v hρ), eventually_ge_atTop 0]
        with r h1 h2
      rw [Real.dist_eq, sub_zero, abs_of_pos (hT r).1]
      exact h1 (S r) (huv s₀ hs₀ _ (hSH r)) (T r) (hT r).1 (hT r).2 (by
        rw [hST', max_eq_left h2])
    obtain ⟨h1, h2, h3, h4⟩ := hfin S T hSc hTc hT hS0 hSH
      (fun r hr => by rw [hST', max_eq_left hr])
      (fun r => by rw [hST']; exact hcur' _ (le_max_right _ _)) x hxd
      (tendsto_symm_conePt hx h0 hT hTlim)
    exact ⟨h1, h2, x, mem_of_mem_nhds hV, hxd, h3, h4, Or.inl ⟨hnp, rfl⟩⟩
  · -- the half-leaf of `σ` ends at another point `n` of `∂ℍ²₊`
    have hnb := isoField_mem_bdPlus hε hσ
    have hnn : isoField ε σ ≠ -C.pt := fun h => by
      have h1 := HS.neg_mem_bdMinus_iff.2 hp
      rw [← h] at h1
      have h2 := HS.region_eq_of_mem hnb
      rw [HS.region_eq_of_mem h1] at h2
      exact absurd h2 (by decide)
    have hnt : tpMk C.pt (isoDir ε (σ : 𝕄)) ≠ 0 := by
      rw [← hn]; exact (tpMk_ne_zero_iff C.pt).2 ⟨hnp, hnn⟩
    set l : ℝ → ℝ := fun r => max 0 (min r 1) with hl
    have hl0 : ∀ r, 0 ≤ l r := fun r => le_max_left _ _
    have hl1 : ∀ r, l r ≤ 1 := fun r => max_le zero_le_one (min_le_right _ _)
    have hlc : Continuous l := continuous_const.max (continuous_id.min continuous_const)
    have hvne : ∀ r, tpMk C.pt ((1 - l r) • (σ : 𝕄) + l r • isoDir ε (σ : 𝕄)) ≠ 0 := fun r => by
      rcases (hl1 r).lt_or_eq with h | h
      · exact tpMk_leaf_ne_zero hq hε hσ (sub_pos.2 h) _
      · rw [h, sub_self, zero_smul, zero_add, one_smul]; exact hnt
    have hl00 : l 0 = 0 := by simp [hl]
    have hl11 : l 1 = 1 := by simp [hl]
    obtain ⟨S, T, hSc, hTc, hT, hS0, hSH, hST⟩ := exists_cone_lift_vec Δ hH
      (v := fun r => (1 - l r) • (σ : 𝕄) + l r • isoDir ε (σ : 𝕄))
      (((continuous_const.sub hlc).smul continuous_const).add (hlc.smul continuous_const))
      hvne
      (fun r => by
        simp only [hl00, sub_zero, one_smul, zero_smul, add_zero]
        exact dirOf_leaf_ne_neg hq hε hσ (sub_nonneg.2 (hl1 r)) (hvne r)) σ (s₀ := s₀)
      (by simp only [hl00, sub_zero, one_smul, zero_smul, add_zero]; exact hs₀d)
    have hST1 : arcPt C.pt (Δ.vlift (S 1)) (T 1) = isoField ε σ := by
      rw [hST, hl11, sub_self, zero_smul, zero_add, one_smul]; rfl
    set ρ : ℝ → ℝ := fun r => 1 - (1 + max r 0)⁻¹ with hρ
    have hpos : ∀ r : ℝ, (0 : ℝ) < 1 + max r 0 := fun r => by
      linarith [le_max_right r 0]
    have hρc : Continuous ρ := continuous_const.sub
      ((continuous_const.add (continuous_id.max continuous_const)).inv₀ fun r => (hpos r).ne')
    have hρI : ∀ r, 0 ≤ ρ r ∧ ρ r ≤ 1 := fun r => by
      have h1 : (1 + max r 0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [le_max_right r 0])
      have h2 := inv_pos.2 (hpos r)
      constructor <;> simp only [hρ] <;> linarith
    have hlρ : ∀ r, l (ρ r) = ρ r := fun r => by
      simp only [hl]; rw [min_eq_left (hρI r).2, max_eq_right (hρI r).1]
    have hST' : ∀ r, arcPt C.pt (Δ.vlift (S (ρ r))) (T (ρ r)) = isoCurve ε σ (max r 0) :=
      fun r => by
        rw [hST, hlρ, (isoCurve_eq_convex hε hσ (le_max_right r 0) σ).2, hn]
        have h1 := (hpos r).ne'
        have h2 : ρ r = max r 0 * (1 + max r 0)⁻¹ := by
          simp only [hρ]; field_simp; ring
        rw [← h2]
        simp only [hρ, sub_sub_cancel]
    have hρ0 : ρ 0 = 0 := by simp [hρ]
    have hρlim : Tendsto ρ atTop (𝓝 1) := by
      have h1 : Tendsto (fun r : ℝ => 1 + max r 0) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 (tendsto_atTop_mono (fun r => le_max_left r 0) tendsto_id)
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp h1)
      rwa [sub_zero] at this
    have hT1δ : T 1 < δ := hend' (S 1) (huv s₀ hs₀ _ (hSH 1)) (T 1) (hT 1).1 (hT 1).2 hST1
    obtain ⟨htgt1, hzV⟩ := hlow (S 1) (T 1) (hT 1).1 (hT 1).2 hT1δ
    have hzb : φ.symm (conePt Δ (S 1) (T 1)) ∈ A.regPiece .bdPlus :=
      (mem_regPiece_conePt hφ (hT 1).1 (hT 1).2 htgt1).2 (by rw [hST1]; exact hnb)
    have hzd := notMem_regDeSitter_of_bdPlus hzb
    have hlim : Tendsto (fun r => φ.symm (conePt Δ (S (ρ r)) (T (ρ r)))) atTop
        (𝓝 (φ.symm (conePt Δ (S 1) (T 1)))) :=
      (φ.continuousAt_symm htgt1).tendsto.comp
        (((continuous_conePt Δ hSc hTc).tendsto 1).comp hρlim)
    obtain ⟨h1, h2, h3, h4⟩ := hfin (S ∘ ρ) (T ∘ ρ) (hSc.comp hρc) (hTc.comp hρc)
      (fun r => hT _) (by rw [Function.comp_apply, hρ0, hS0]) (fun r => hSH _)
      (fun r hr => by simp only [Function.comp_apply]; rw [hST', max_eq_left hr])
      (fun r => by simp only [Function.comp_apply]; rw [hST']; exact hcur' _ (le_max_right _ _))
      _ hzd hlim
    exact ⟨h1, h2, _, hzV, hzd, h3, h4, Or.inr ⟨hnp, hzb⟩⟩

end Core

/-! ## 5. The ends of the half-leaves near a light-like point of degree `≥ 1` -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x : M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The future half-leaves near a light-like point over `∂ℍ²₊` of degree `≥ 1`.** `M` Hausdorff,
`A` a singular HS-structure, `C` a link of `x` at `p̄` with `C.pt ∈ ∂ℍ²₊` and degree `≥ 1`, `ε = ±1`,
`V` a neighbourhood of `x`: every regular de Sitter point `q` near `x` has its future `ε`-half-leaf
inside `V`, and it converges to a point `z ∈ V` outside the regular de Sitter part, which is `x` or a
regular photon of `∂ℍ²₊(Σ)`. -/
theorem future_sink [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsApexLink x C)
    (hp : C.pt ∈ HS.piece 2 .bdPlus) (hk : 1 ≤ C.linkType.degree) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → ∃ z ∈ V, z ∉ A.regDeSitter ∧ FutureEnd A ε q z ∧
      {w | A.IsoFutLeafRel ε q w} ⊆ V ∧ (z = x ∨ z ∈ A.regPiece .bdPlus) := by
  haveI := C.nonempty
  have hxs := h.mem_sing
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  obtain ⟨W, hW, hcore⟩ := exists_nhds_core hε hx hφ h0 hp hk hV 0 1
  obtain ⟨δ, hδ, hδW⟩ := exists_height_of_nhds Δ 0 1 hW
  have hopen : {q | BiSusp.ht q < min δ Real.pi} ∈ 𝓝 (φ x) :=
    (isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds (by
      show BiSusp.ht (φ x) < _; rw [h0]; exact lt_min hδ Real.pi_pos)
  filter_upwards [φ.open_source.mem_nhds hx, (φ.continuousAt hx).preimage_mem_nhds hopen]
    with q hq hqt hqd
  have hqs : q ∉ A.sing := (A.mem_regDeSitter_iff.1 hqd).1
  have hnp : φ q ∉ BiSusp.poles L := fun h => hqs ((hφ.1 q hq).1 h)
  obtain ⟨ht0, htπ⟩ := BiSusp.notMem_poles_iff.1 hnp
  obtain ⟨σ, t, hmk⟩ := BiSusp.mk_surjective (φ q)
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  obtain ⟨n, hn⟩ := PhotonSides.exists_int_add_mem 0 s
  rw [← hmk, BiSusp.ht_mk] at ht0 htπ
  have htlt : (t : ℝ) < min δ Real.pi := by
    have : BiSusp.ht (φ q) < min δ Real.pi := hqt
    rwa [← hmk, BiSusp.ht_mk] at this
  have hcp : conePt Δ (s + n) t = φ q := by
    rw [conePt, projIcc_val, Δ.periodic.add_int, hmk]
  have hsymm : φ.symm (conePt Δ (s + n) t) = q := by rw [hcp, φ.left_inv hq]
  have htgt : conePt Δ (s + n) t ∈ φ.target := by rw [hcp]; exact φ.map_source hq
  have hsI : s + n ∈ Icc (0 : ℝ) 1 := ⟨hn.1, by linarith [hn.2]⟩
  have hds : arcPt C.pt (Δ.vlift (s + n)) t ∈ HS.piece 2 .deSitter :=
    (mem_regPiece_conePt (P := .deSitter) hφ ht0 htπ htgt).1 (by rw [hsymm]; exact hqd)
  obtain ⟨-, -, z, hzV, hzd, hE, hsub, hz⟩ := hcore (s + n) hsI t ht0 htπ
    (hδW _ hsI t ht0 (htlt.trans_le (min_le_left _ _))) hds
  rw [hsymm] at hE hsub
  exact ⟨z, hzV, hzd, hE, hsub, hz.imp And.right And.right⟩

/-- The structure `LeafNotTrapped.antipodal A` is `A⁻` of `GX.Lorentz.ThierryCrunch`. -/
theorem antipodal_eq_neg (A : SingularHSStructure M) : antipodal A = A.neg := rfl

/-- **The past half-leaves near a light-like point over `∂ℍ²₋` of degree `≥ 1`**: the same with the
past half-leaves and the photons of `∂ℍ²₋(Σ)`. -/
theorem past_sink [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsApexLink x C)
    (hp : C.pt ∈ HS.piece 2 .bdMinus) (hk : 1 ≤ C.linkType.degree) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → ∃ z ∈ V, z ∉ A.regDeSitter ∧ PastEnd A ε q z ∧
      {w | A.IsoFutLeafRel ε w q} ⊆ V ∧ (z = x ∨ z ∈ A.regPiece .bdMinus) := by
  have h1 := future_sink (A := antipodal A) (ε := -ε) (neg_sq_eq_one hε)
    (by rw [antipodal_eq_neg]; exact h.neg) (neg_mem_bdPlus_iff'.2 hp)
    (by rw [GammaLinkCircle.linkType_degree_neg hk]; exact hk) hV
  rw [regDeSitter_antipodal, regPiece_bdPlus_antipodal] at h1
  simp only [FutureEnd, isoFutLeafRel_antipodal hε] at h1
  exact h1

/-! ### Both alternatives occur -/

/-- Every point of `∂ℍ²₊` is the end of the future `ε`-half-leaf of some point of `dS²`. -/
theorem exists_isoField_eq (hε : ε ^ 2 = 1) {m : HS 2} (hm : m ∈ HS.piece 2 .bdPlus) :
    ∃ τ ∈ HS.piece 2 .deSitter, isoField ε τ = m := by
  obtain ⟨v, hv⟩ : ∃ v : HS.piece 2 .bdPlus, v ≠ ⟨m, hm⟩ := by
    by_contra hcon
    push Not at hcon
    exact dsLabel_ne (one_pow 2) isoBaseDS ((hcon _).trans (hcon _).symm)
  set τ := dsOfPair ε hε ⟨(v, ⟨m, hm⟩), hv⟩ with hτ
  refine ⟨τ, τ.2, ?_⟩
  have h1 := coe_isoField_eq_iota hε ⟨(τ : HS 2), mem_closedDS_of_mem_deSitter τ.2⟩
  have h2 : dsLabel (-ε) (neg_sq_eq_one hε) τ = ⟨m, hm⟩ := dsLabel_neg_dsOfPair hε _
  exact h1.trans (congrArg Subtype.val h2)

/-- Near `p ∈ ∂ℍ²₊` there are points of `dS²` whose future `ε`-half-leaf ends at `p`, and points whose
future `ε`-half-leaf ends elsewhere. -/
theorem exists_near_both (hε : ε ^ 2 = 1) {p : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) {W : Set (HS 2)}
    (hW : W ∈ 𝓝 p) :
    (∃ σ ∈ W, σ ∈ HS.piece 2 .deSitter ∧ isoField ε σ = p) ∧
      ∃ σ ∈ W, σ ∈ HS.piece 2 .deSitter ∧ isoField ε σ ≠ p := by
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ∃ σ ∈ W, σ ∈ HS.piece 2 .deSitter ∧ isoField ε σ = p := by
    intro ε hε
    obtain ⟨τ, hτ, hτp⟩ := exists_isoField_eq hε hp
    have h := tendsto_isoCurve_atTop hε hτ
    rw [hτp] at h
    obtain ⟨r, hr⟩ := (h.eventually hW).exists
    exact ⟨_, hr, isoCurve_mem_deSitter hε hτ r,
      (((mem_isoLeaf_iff' hε hτ).1 (isoCurve_mem_isoLeaf ε τ r)).2).trans hτp⟩
  refine ⟨key ε hε, ?_⟩
  obtain ⟨σ, hσW, hσ, h⟩ := key (-ε) (neg_sq_eq_one hε)
  refine ⟨σ, hσW, hσ, fun h' => ?_⟩
  rcases sq_eq_one_iff.1 hε with rfl | rfl
  · exact isoField_ne hσ (h'.trans h.symm)
  · rw [neg_neg] at h
    exact isoField_ne hσ (h.trans h'.symm)

/-- **Both alternatives of `future_sink` occur in every neighbourhood of `x`**: a half-leaf that ends at
`x` itself, and one that ends at another point, a regular photon of `∂ℍ²₊(Σ)`. -/
theorem future_both [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsApexLink x C)
    (hp : C.pt ∈ HS.piece 2 .bdPlus) (hk : 1 ≤ C.linkType.degree) {V : Set M} (hV : V ∈ 𝓝 x) :
    (∃ q ∈ V, q ∈ A.regDeSitter ∧ FutureEnd A ε q x) ∧
      ∃ q ∈ V, q ∈ A.regDeSitter ∧ ∃ z ∈ V, z ≠ x ∧ z ∈ A.regPiece .bdPlus ∧ FutureEnd A ε q z := by
  have hxs := h.mem_sing
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hp.1
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  -- a compact interval of directions onto `ℓ(p)`
  obtain ⟨θ, H, hH⟩ := exists_devHomeo Δ hk
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, ∀ d : Link C.pt, ∃ s ∈ Icc a b, Δ.d s = d := by
    have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).image H.symm.continuous
    obtain ⟨a, ha⟩ := hK.bddBelow
    obtain ⟨b, hb⟩ := hK.bddAbove
    refine ⟨a, b, fun d => ?_⟩
    obtain ⟨t, rfl⟩ := linkCover_surjective C.pt θ d
    obtain ⟨n, h1, h2, h3⟩ := exists_linkCover_eq_Ico θ 0 t
    have hm : H.symm (t - 2 * n) ∈ H.symm '' Icc (0 : ℝ) 2 :=
      mem_image_of_mem _ ⟨h1, by linarith⟩
    exact ⟨_, ⟨ha hm, hb hm⟩, by rw [← hH, H.apply_symm_apply, h3]⟩
  obtain ⟨W, hW, hcore⟩ := exists_nhds_core hε hx hφ h0 hp hk hV a b
  -- every point of `W ∩ dS²` is over some `[E s₀, t₀]`
  have key : ∀ σ ∈ W, σ ∈ HS.piece 2 .deSitter → ∃ q ∈ V, q ∈ A.regDeSitter ∧
      ∃ z ∈ V, FutureEnd A ε q z ∧ ((isoField ε σ = C.pt ∧ z = x) ∨
        (isoField ε σ ≠ C.pt ∧ z ∈ A.regPiece .bdPlus)) := by
    intro σ hσW hσ
    have hσ0 : tpMk C.pt (σ : 𝕄) ≠ 0 := by
      have := tpMk_leaf_ne_zero hq hε hσ one_pos 0
      rwa [one_smul, zero_smul, add_zero] at this
    obtain ⟨s₀, hs₀, hd⟩ := hab (dirOf C.pt (σ : 𝕄))
    obtain ⟨ht0, htπ⟩ := arcAngle_mem C.pt hσ0 (Δ.tpMk_vlift_ne s₀)
    have he := arcPt_arcAngle C.pt hσ0 (Δ.tpMk_vlift_ne s₀) (by rw [Δ.dirOf_vlift, hd])
    obtain ⟨h1, h2, z, hzV, -, h3, -, h4⟩ :=
      hcore s₀ hs₀ _ ht0 htπ (by rw [he]; exact hσW) (by rw [he]; exact hσ)
    rw [he] at h4
    exact ⟨_, h1, h2, z, hzV, h3, h4⟩
  obtain ⟨⟨σ, hσW, hσ, hσp⟩, σ', hσW', hσ', hσp'⟩ := exists_near_both hε hp hW
  constructor
  · obtain ⟨q, hqV, hqd, z, -, hE, hz⟩ := key σ hσW hσ
    rcases hz with ⟨-, rfl⟩ | ⟨h, -⟩
    · exact ⟨q, hqV, hqd, hE⟩
    · exact absurd hσp h
  · obtain ⟨q, hqV, hqd, z, hzV, hE, hz⟩ := key σ' hσW' hσ'
    rcases hz with ⟨h, -⟩ | ⟨-, hzb⟩
    · exact absurd h hσp'
    · refine ⟨q, hqV, hqd, z, hzV, ?_, hzb, hE⟩
      rintro rfl
      exact A.regPiece_subset_compl_sing _ hzb hxs

/-- **Both alternatives of `past_sink` occur in every neighbourhood of `x`.** -/
theorem past_both [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsApexLink x C)
    (hp : C.pt ∈ HS.piece 2 .bdMinus) (hk : 1 ≤ C.linkType.degree) {V : Set M} (hV : V ∈ 𝓝 x) :
    (∃ q ∈ V, q ∈ A.regDeSitter ∧ PastEnd A ε q x) ∧
      ∃ q ∈ V, q ∈ A.regDeSitter ∧ ∃ z ∈ V, z ≠ x ∧ z ∈ A.regPiece .bdMinus ∧ PastEnd A ε q z := by
  have h1 := future_both (A := antipodal A) (ε := -ε) (neg_sq_eq_one hε)
    (by rw [antipodal_eq_neg]; exact h.neg) (neg_mem_bdPlus_iff'.2 hp)
    (by rw [GammaLinkCircle.linkType_degree_neg hk]; exact hk) hV
  rw [regDeSitter_antipodal, regPiece_bdPlus_antipodal] at h1
  simp only [FutureEnd, isoFutLeafRel_antipodal hε] at h1
  exact h1

end Main

/-! ## 6. Instances -/

section Instances

/-- A circle of type `.lightlike b c 2` has degree `2` and its point is in `∂ℍ²±`, of sign `b`. -/
theorem lightlike_two_data {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {b c : Bool}
    (hC : C.HasType (.lightlike b c 2)) :
    C.linkType.degree = 2 ∧ C.pt ∈ HS.piece 2 (bdPiece b) := by
  refine ⟨by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl, HS.mem_piece_iff_region.2 ?_⟩
  obtain ⟨θ, -, E, D, f, -, hT⟩ := hC
  cases c <;> exact hT.1

/-- **Instance, the massless particles over `∂ℍ²₊`** (types `.lightlike true c 2`, both `c`, both `ε`):
the apex `x = p̄` of the suspension of such a circle satisfies every hypothesis of `future_sink`, and
the conclusions of `future_sink` and `future_both` hold there. -/
theorem future_instance_lightlike (c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (x : BiSusp L), C.HasType (.lightlike true c 2) ∧ C.linkType.degree = 2 ∧
      C.pt ∈ HS.piece 2 .bdPlus ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      T2Space (BiSusp L) ∧ Δ.suspStructure.IsApexLink x C ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → ∀ V ∈ 𝓝 x,
        (∀ᶠ q in 𝓝 x, q ∈ Δ.suspStructure.regDeSitter → ∃ z ∈ V, z ∉ Δ.suspStructure.regDeSitter ∧
          FutureEnd Δ.suspStructure ε q z ∧ {w | Δ.suspStructure.IsoFutLeafRel ε q w} ⊆ V ∧
          (z = x ∨ z ∈ Δ.suspStructure.regPiece .bdPlus)) ∧
        (∃ q ∈ V, q ∈ Δ.suspStructure.regDeSitter ∧ FutureEnd Δ.suspStructure ε q x) ∧
        ∃ q ∈ V, q ∈ Δ.suspStructure.regDeSitter ∧ ∃ z ∈ V, z ≠ x ∧
          z ∈ Δ.suspStructure.regPiece .bdPlus ∧ FutureEnd Δ.suspStructure ε q z := by
  obtain ⟨L, _, C, Δ, hC, hA, -⟩ := PhotonSides.exists_massless_sides true c
  haveI := C.nonempty
  haveI := hA.1.t2Space
  obtain ⟨hk, hp⟩ := lightlike_two_data hC
  have hp' : C.pt ∈ HS.piece 2 .bdPlus := hp
  have hk' : 1 ≤ C.linkType.degree := by rw [hk]; norm_num
  exact ⟨L, inferInstance, C, Δ, BiSusp.north L, hC, hk, hp', hA, inferInstance, Δ.isApexLink_north,
    fun ε hε V hV => ⟨future_sink hε Δ.isApexLink_north hp' hk' hV,
      future_both hε Δ.isApexLink_north hp' hk' hV⟩⟩

/-- **Instance, the massless particles over `∂ℍ²₋`** (types `.lightlike false c 2`, both `c`, both `ε`),
for the past half-leaves. -/
theorem past_instance_lightlike (c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (x : BiSusp L), C.HasType (.lightlike false c 2) ∧ C.linkType.degree = 2 ∧
      C.pt ∈ HS.piece 2 .bdMinus ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      T2Space (BiSusp L) ∧ Δ.suspStructure.IsApexLink x C ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → ∀ V ∈ 𝓝 x,
        (∀ᶠ q in 𝓝 x, q ∈ Δ.suspStructure.regDeSitter → ∃ z ∈ V, z ∉ Δ.suspStructure.regDeSitter ∧
          PastEnd Δ.suspStructure ε q z ∧ {w | Δ.suspStructure.IsoFutLeafRel ε w q} ⊆ V ∧
          (z = x ∨ z ∈ Δ.suspStructure.regPiece .bdMinus)) ∧
        (∃ q ∈ V, q ∈ Δ.suspStructure.regDeSitter ∧ PastEnd Δ.suspStructure ε q x) ∧
        ∃ q ∈ V, q ∈ Δ.suspStructure.regDeSitter ∧ ∃ z ∈ V, z ≠ x ∧
          z ∈ Δ.suspStructure.regPiece .bdMinus ∧ PastEnd Δ.suspStructure ε q z := by
  obtain ⟨L, _, C, Δ, hC, hA, -⟩ := PhotonSides.exists_massless_sides false c
  haveI := C.nonempty
  haveI := hA.1.t2Space
  obtain ⟨hk, hp⟩ := lightlike_two_data hC
  have hp' : C.pt ∈ HS.piece 2 .bdMinus := hp
  have hk' : 1 ≤ C.linkType.degree := by rw [hk]; norm_num
  exact ⟨L, inferInstance, C, Δ, BiSusp.north L, hC, hk, hp', hA, inferInstance, Δ.isApexLink_north,
    fun ε hε V hV => ⟨past_sink hε Δ.isApexLink_north hp' hk' hV,
      past_both hε Δ.isApexLink_north hp' hk' hV⟩⟩

/-- **Instance, the trivial holonomy `δ²`, future**: at some `p ∈ ∂ℍ²₊` the regular link `ℓ(p)` has type
`.trivialHolonomy 2`, and for every developing data (there is one, `nonempty_devData`) the apex `p̄` of its suspension, a regular photon
declared singular, satisfies every hypothesis of `future_sink`; the conclusions, both `ε`. -/
theorem future_instance_regular :
    ∃ p ∈ HS.piece 2 .bdPlus, (GammaLinkCircle.regular p).HasType (.trivialHolonomy 2) ∧
      (GammaLinkCircle.regular p).linkType.degree = 2 ∧
      ∀ Δ : (GammaLinkCircle.regular p).DevData,
        IsSingularHSSurface (BiSusp (Link p)) Δ.suspStructure ∧ T2Space (BiSusp (Link p)) ∧
        ∃ x : BiSusp (Link p), Δ.suspStructure.IsApexLink x (GammaLinkCircle.regular p) ∧
          ∀ ε : ℝ, ε ^ 2 = 1 → ∀ V ∈ 𝓝 x,
            (∀ᶠ q in 𝓝 x, q ∈ Δ.suspStructure.regDeSitter →
              ∃ z ∈ V, z ∉ Δ.suspStructure.regDeSitter ∧ FutureEnd Δ.suspStructure ε q z ∧
                {w | Δ.suspStructure.IsoFutLeafRel ε q w} ⊆ V ∧
                (z = x ∨ z ∈ Δ.suspStructure.regPiece .bdPlus)) ∧
            (∃ q ∈ V, q ∈ Δ.suspStructure.regDeSitter ∧ FutureEnd Δ.suspStructure ε q x) ∧
            ∃ q ∈ V, q ∈ Δ.suspStructure.regDeSitter ∧ ∃ z ∈ V, z ≠ x ∧
              z ∈ Δ.suspStructure.regPiece .bdPlus ∧ FutureEnd Δ.suspStructure ε q z := by
  obtain ⟨p, hp, hC, hΔ⟩ := PhotonSides.exists_trivialHolonomy_sides true
  have hp' : (GammaLinkCircle.regular p).pt ∈ HS.piece 2 .bdPlus := hp
  have hk : (GammaLinkCircle.regular p).linkType.degree = 2 := by
    rw [GammaLinkCircle.hasType_iff.1 hC]; rfl
  have hk' : 1 ≤ (GammaLinkCircle.regular p).linkType.degree := by rw [hk]; norm_num
  refine ⟨p, hp, hC, hk, fun Δ => ?_⟩
  haveI := (GammaLinkCircle.regular p).nonempty
  have hA := (hΔ Δ).1
  haveI := hA.1.t2Space
  exact ⟨hA, inferInstance, BiSusp.north (Link p), Δ.isApexLink_north, fun ε hε V hV =>
    ⟨future_sink hε Δ.isApexLink_north hp' hk' hV, future_both hε Δ.isApexLink_north hp' hk' hV⟩⟩

/-- **Instance, the trivial holonomy `δ²`, past**: the same at some `p ∈ ∂ℍ²₋` for the past
half-leaves. -/
theorem past_instance_regular :
    ∃ p ∈ HS.piece 2 .bdMinus, (GammaLinkCircle.regular p).HasType (.trivialHolonomy 2) ∧
      (GammaLinkCircle.regular p).linkType.degree = 2 ∧
      ∀ Δ : (GammaLinkCircle.regular p).DevData,
        IsSingularHSSurface (BiSusp (Link p)) Δ.suspStructure ∧ T2Space (BiSusp (Link p)) ∧
        ∃ x : BiSusp (Link p), Δ.suspStructure.IsApexLink x (GammaLinkCircle.regular p) ∧
          ∀ ε : ℝ, ε ^ 2 = 1 → ∀ V ∈ 𝓝 x,
            (∀ᶠ q in 𝓝 x, q ∈ Δ.suspStructure.regDeSitter →
              ∃ z ∈ V, z ∉ Δ.suspStructure.regDeSitter ∧ PastEnd Δ.suspStructure ε q z ∧
                {w | Δ.suspStructure.IsoFutLeafRel ε w q} ⊆ V ∧
                (z = x ∨ z ∈ Δ.suspStructure.regPiece .bdMinus)) ∧
            (∃ q ∈ V, q ∈ Δ.suspStructure.regDeSitter ∧ PastEnd Δ.suspStructure ε q x) ∧
            ∃ q ∈ V, q ∈ Δ.suspStructure.regDeSitter ∧ ∃ z ∈ V, z ≠ x ∧
              z ∈ Δ.suspStructure.regPiece .bdMinus ∧ PastEnd Δ.suspStructure ε q z := by
  obtain ⟨p, hp, hC, hΔ⟩ := PhotonSides.exists_trivialHolonomy_sides false
  have hp' : (GammaLinkCircle.regular p).pt ∈ HS.piece 2 .bdMinus := hp
  have hk : (GammaLinkCircle.regular p).linkType.degree = 2 := by
    rw [GammaLinkCircle.hasType_iff.1 hC]; rfl
  have hk' : 1 ≤ (GammaLinkCircle.regular p).linkType.degree := by rw [hk]; norm_num
  refine ⟨p, hp, hC, hk, fun Δ => ?_⟩
  haveI := (GammaLinkCircle.regular p).nonempty
  have hA := (hΔ Δ).1
  haveI := hA.1.t2Space
  exact ⟨hA, inferInstance, BiSusp.north (Link p), Δ.isApexLink_north, fun ε hε V hV =>
    ⟨past_sink hε Δ.isApexLink_north hp' hk' hV, past_both hε Δ.isApexLink_north hp' hk' hV⟩⟩

end Instances

end LeafSinkLight

end GX
