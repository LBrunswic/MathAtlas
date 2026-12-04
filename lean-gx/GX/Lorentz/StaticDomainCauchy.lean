import GX.BBS.AdSCoverStatic
import Causal.CausalIsoInvariance
import Causal.Flat.Cosmological

/-!
# The slice `t = 0` of a static spacetime is a Cauchy surface of the domain `{-g(x) < t < f(x)}`, and the slice `θ = 0` of `ũAdS₃` is a Cauchy surface of `{|θ| + d(Y, Y₀) < π/2}`

Target `T-bbs-ads-domain-cauchy` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N21 § 2; source of the need:
`lean-gx/campaign/T-bbs-s6-coincide/AUDIT-1.json`, finding 1). Background prose of
`papers/bbs/legacy/labeled/colI_v1.tex` l.446–451; no ledger label, nothing is marked.
0 `sorry`, standard axioms only. Imports the strict `GX.BBS.AdSCoverStatic` and two strict
lean-causal modules, `Causal.CausalIsoInvariance` and `Causal.Flat.Cosmological` (allowed under
`GX/Lorentz/` by DEC-33).

> Let `X` be a geodesic metric space and `f : X → ℝ` 1-Lipschitz, with `{x | c ≤ f x}` complete
> for every `c > 0`. Put `U_f := {(t, x) | |t| < f x}`, which is open. Then `{t = 0} ⊆ U_f` is a
> Cauchy surface of `U_f` for `staticCausality X`. (N21 § 2, **[r]**)

> Take `X = AdSHemi 2` and `f = π/2 − d(·, of 0)`. […] The domain is
> `{z | |θ_z| + d(Y_z, pole) < π/2}`, AUDIT-1's. (N21 § 2, **[r]**)

## Main declarations

* **The static lemma, generalised**, `GX.isCauchySurfaceOn_staticDomain`: for `X` a metric
  `Causal.GeodesicSpace`, `f, g : X → ℝ` 1-Lipschitz (`LipschitzWith 1`), with `{f ≥ c}` and
  `{g ≥ c}` complete for every `c > 0`, and `0 < f x ↔ 0 < g x`, the slice `{p | p.1 = 0}` is a
  Cauchy surface (`Causal.Causality.IsCauchySurfaceOn`) of `GX.staticDomain g f =
  {-g(x) < t < f(x)}` for `Causal.staticCausality X`. **The note's form** is
  `GX.isCauchySurfaceOn_staticDomain_self` (`g = f`, `U_f = {|t| < f(x)}`,
  `GX.mem_staticDomain_self_iff`). Proof: on the slab template
  (`Causal.Flat.isCauchySurfaceOn_timeSlab`);
  along an inextensible curve with `t > 0` throughout, `f(x) − t` does not increase toward the
  past, the past tail lies in the complete `{f ≥ c}`, `c = f(x(s₀)) − t(s₀) > 0`, and converges
  (`GX.static_exists_tendsto_nhdsGT`) to a point of the closed `{c ≤ f(x) − t, 0 ≤ t} ⊆ U`, where
  the curve extends (`GX.staticCausality_pastExtensible_of_tail`, through
  `Causal.Causality.pastExtensible_of_tendsto_opens` and the `arctan` reparametrisation); `t < 0`
  is dual (`GX.staticCausality_futureExtensible_of_tail`, with `g`); otherwise the intermediate
  value theorem; uniqueness by `Causal.staticLe.eq_of_fst_eq`.
* **The slice is acausal and achronal**: `GX.staticCausality_isAcausal_slice` (`IsAcausal`, every
  level `c`), `GX.staticCausality_slice_acausal_achronal` (relationally, in every open set).
* **Instances** (every hypothesis inhabited): the slab `f ≡ 1`
  (`GX.isCauchySurfaceOn_staticDomain_slab`), an asymmetric slab `g ≡ 1`, `f ≡ 2`
  (`GX.isCauchySurfaceOn_staticDomain_asymmetric`), the diamond `f = 1 − ‖x‖`
  (`GX.isCauchySurfaceOn_staticDomain_diamond`), all on `EuclideanSpace ℝ (Fin 2)`; and the
  hemisphere below, where `X` is **not** complete.
* **`ũAdS₃`**: `GX.AdSHemi.lipschitzWith_pole`, `GX.AdSHemi.isComplete_superlevel_pole` (for
  `c > 0` the superlevel set is the closed round ball of radius `π/2 − c`, whose gnomonic
  coordinate is bounded by `1/cos(π/2 − c)`, hence compact, every `d`);
  `GX.isCausalIso_adsStaticHomeo` (`Causal.IsCausalIso adsCoverCausality
  (staticCausality (AdSHemi 2)) adsStaticHomeo`, from `GX.adsCoverCausality_iff_static`); and
  **`GX.adsCoverCausality_isCauchySurfaceOn_adsStaticDomain`**: the slice `{z | z.angle = 0}` is
  a Cauchy surface of `GX.adsStaticDomain = {z | |z.angle| + adsSphDist (adsCentre 0) z < π/2}`
  for `adsCoverCausality`, by `Causal.IsCausalIso.isCauchySurfaceOn_image_iff`.

## Hypothesis checklist

| N21 § 2 | here |
|---|---|
| `X` geodesic metric space | ✓ carried (`MetricSpace X`, `Causal.GeodesicSpace X`) |
| `f` 1-Lipschitz | ✓ carried (`LipschitzWith 1 f`) |
| `{f ≥ c}` complete, `c > 0` | ✓ carried |
| `U_f = {|t| < f(x)}` | ✓ as `staticDomain f f`; ⚠ generalised to `{-g(x) < t < f(x)}` with `0 < f ↔ 0 < g` (automatic for `g = f`) |
| `{t = 0}` Cauchy surface of `U_f` | ✓ `IsCauchySurfaceOn` (every inextensible causal curve of `U_f` meets it exactly once) |
| relationally acausal and achronal (roadmap) | ✓ in every open set |
| ũAdS₃: `X = AdSHemi 2`, `f = π/2 − d(·, of 0)` | ✓ |

## SCOPE (disclosed)

* **(a) The record form is not here.** The Cauchy surface is `IsCauchySurfaceOn` for
  `adsCoverCausality`, not `IsCauchySurfaceFor` in `adsCoverStructure.restrictOpens`
  (`T-bbs-ads-cauchy-record`); the slice's `C¹` space-likeness is not treated.
* **(b) The positivity clause `0 < f x ↔ 0 < g x`** is needed only in the asymmetric form: at a
  limit point the bound obtained is on one of `f, g`, and the clause transfers it to the other.
* **(c) No cross-check with `Causal.Flat.isCauchySurfaceOn_timeSlab`**: that lemma is for
  `Causal.Flat.minkowski d` on `Minkowski d`, not for `staticCausality` on `ℝ × EuclideanSpace`;
  the two causalities are not identified here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
`51cbb004` (`Causal.CausalIsoInvariance`, `Causal.Flat.Cosmological`, `Causal.Static` through them).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-! ## 1. Extension of a causal curve of an open set of a static spacetime at a convergent end -/

section Static

variable {X : Type*} [MetricSpace X]

/-- In a static spacetime, `J⁻_W(p) ≠ {p}` at every point `p` of an open set `W`. -/
theorem staticCausality_Jminus_ne_singleton_of_mem [Causal.GeodesicSpace X]
    {W : TopologicalSpace.Opens (ℝ × X)} {p : ℝ × X} (hp : p ∈ W) :
    (Causal.staticCausality X).Jminus W {p} ≠ {p} := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 W.isOpen p hp
  intro h
  set p' : ℝ × X := (p.1 - δ / 4, p.2) with hp'
  have hle : Causal.staticLe (W : Set (ℝ × X)) p' p := by
    refine Causal.staticLe_of_ball (ρ := δ / 2) (fun z hz => hball ?_) (by simp [p']; linarith)
      (by simp [p']; linarith) (by simp [p']; linarith)
    have h1 : dist p' p = δ / 4 := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      simp only [p']
      rw [show p.1 - δ / 4 - p.1 = -(δ / 4) by ring, abs_neg, abs_of_pos (by linarith)]
      exact max_eq_left (by linarith)
    rw [Metric.mem_ball]
    linarith [dist_triangle z p' p]
  have hmem : p' ∈ (Causal.staticCausality X).Jminus W {p} := ⟨p, rfl, hle⟩
  rw [h, mem_singleton_iff, Prod.ext_iff] at hmem
  simp only [p'] at hmem
  linarith [hmem.1]

/-- In a static spacetime, `J⁺_W(p) ≠ {p}` at every point `p` of an open set `W`. -/
theorem staticCausality_Jplus_ne_singleton_of_mem [Causal.GeodesicSpace X]
    {W : TopologicalSpace.Opens (ℝ × X)} {p : ℝ × X} (hp : p ∈ W) :
    (Causal.staticCausality X).Jplus W {p} ≠ {p} := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 W.isOpen p hp
  intro h
  set p' : ℝ × X := (p.1 + δ / 4, p.2) with hp'
  have hle : Causal.staticLe (W : Set (ℝ × X)) p p' := by
    refine Causal.staticLe_of_ball (ρ := δ / 2) (fun z hz => hball ?_) (by simp [p']; linarith)
      (by simp [p']; linarith) (by simp [p']; linarith)
    rw [Metric.mem_ball]
    linarith [dist_triangle z p p]
  have hmem : p' ∈ (Causal.staticCausality X).Jplus W {p} := ⟨p, rfl, hle⟩
  rw [h, mem_singleton_iff, Prod.ext_iff] at hmem
  simp only [p'] at hmem
  linarith [hmem.1]

/-- **Convergence at the past end.** A curve `γ` over an interval `J` with infimum `α ∉ J`, whose
time is bounded below, along which `d(γ u, γ u') ≤ t(γ u') − t(γ u)` for `u ≤ u'`, and whose spatial
part lies in a complete set `K` on an initial segment, has a limit at `α`. -/
theorem static_exists_tendsto_nhdsGT {J : Set ℝ} {γ : ℝ → ℝ × X}
    (hle : ∀ u ∈ J, ∀ u' ∈ J, u ≤ u' → dist (γ u).2 (γ u').2 ≤ (γ u').1 - (γ u).1)
    (hJc : J.OrdConnected) {α : ℝ} (hα : IsGLB J α) (hαJ : α ∉ J) {A : ℝ}
    (hA : ∀ u ∈ J, A ≤ (γ u).1) {K : Set X} (hK : _root_.IsComplete K) {u₁ : ℝ} (hu₁ : u₁ ∈ J)
    (hKmem : ∀ u ∈ J, u ≤ u₁ → (γ u).2 ∈ K) : ∃ p, Tendsto γ (𝓝[>] α) (𝓝 p) := by
  have hgt : ∀ u ∈ J, α < u := fun u hu =>
    lt_of_le_of_ne (hα.1 hu) fun he => hαJ (he ▸ hu)
  have hJ : J.Nonempty := ⟨u₁, hu₁⟩
  have hbdd : BddBelow ((fun u => (γ u).1) '' J) := ⟨A, by rintro _ ⟨u, hu, rfl⟩; exact hA u hu⟩
  set σ := sInf ((fun u => (γ u).1) '' J)
  have hcauchy : Cauchy (map γ (𝓝[>] α)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hσ⟩ :=
      exists_lt_of_csInf_lt (hJ.image _) (lt_add_of_pos_right σ hε)
    have hsub := Causal.Flat.Ioo_subset_of_isGLB hJc hα hu₂
    refine ⟨γ '' Ioo α u₂, mem_map.2 (mem_of_superset (Ioo_mem_nhdsGT (hgt u₂ hu₂))
      (subset_preimage_image _ _)), ?_⟩
    have key : ∀ u ∈ Ioo α u₂, ∀ u' ∈ Ioo α u₂, u ≤ u' → dist (γ u) (γ u') < ε :=
      fun u hu u' hu' huu' => by
        have h1 := hle u (hsub hu) u' (hsub hu') huu'
        have h2 := hle u' (hsub hu') u₂ hu₂ hu'.2.le
        have h3 : σ ≤ (γ u).1 := csInf_le hbdd ⟨u, hsub hu, rfl⟩
        have h0 := dist_nonneg (x := (γ u).2) (y := (γ u').2)
        have h0' := dist_nonneg (x := (γ u').2) (y := (γ u₂).2)
        rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact max_lt (by linarith) (by linarith)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    rcases le_total u u' with huu' | huu'
    · exact key u hu u' hu' huu'
    · rw [dist_comm]; exact key u' hu' u hu huu'
  obtain ⟨t, ht⟩ := CompleteSpace.complete (hcauchy.map uniformContinuous_fst)
  have hle' : map Prod.snd (map γ (𝓝[>] α)) ≤ 𝓟 K := by
    rw [le_principal_iff, mem_map, mem_map]
    filter_upwards [Ioo_mem_nhdsGT (hgt u₁ hu₁)] with u hu
    exact hKmem u (Causal.Flat.Ioo_subset_of_isGLB hJc hα hu₁ hu) hu.2.le
  obtain ⟨x, -, hx⟩ := hK _ (hcauchy.map uniformContinuous_snd) hle'
  exact ⟨(t, x), (tendsto_map'_iff.1 ht).prodMk_nhds (tendsto_map'_iff.1 hx)⟩

/-- **Convergence at the future end**, the time reversal of `static_exists_tendsto_nhdsGT`. -/
theorem static_exists_tendsto_nhdsLT {J : Set ℝ} {γ : ℝ → ℝ × X}
    (hle : ∀ u ∈ J, ∀ u' ∈ J, u ≤ u' → dist (γ u).2 (γ u').2 ≤ (γ u').1 - (γ u).1)
    (hJc : J.OrdConnected) {β : ℝ} (hβ : IsLUB J β) (hβJ : β ∉ J) {B : ℝ}
    (hB : ∀ u ∈ J, (γ u).1 ≤ B) {K : Set X} (hK : _root_.IsComplete K) {u₁ : ℝ} (hu₁ : u₁ ∈ J)
    (hKmem : ∀ u ∈ J, u₁ ≤ u → (γ u).2 ∈ K) : ∃ p, Tendsto γ (𝓝[<] β) (𝓝 p) := by
  have hlt : ∀ u ∈ J, u < β := fun u hu =>
    lt_of_le_of_ne (hβ.1 hu) fun he => hβJ (he ▸ hu)
  have hJ : J.Nonempty := ⟨u₁, hu₁⟩
  have hbdd : BddAbove ((fun u => (γ u).1) '' J) := ⟨B, by rintro _ ⟨u, hu, rfl⟩; exact hB u hu⟩
  set τ := sSup ((fun u => (γ u).1) '' J)
  have hcauchy : Cauchy (map γ (𝓝[<] β)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hτ⟩ := exists_lt_of_lt_csSup (hJ.image _) (sub_lt_self τ hε)
    have hsub := Causal.Flat.Ioo_subset_of_isLUB hJc hβ hu₂
    refine ⟨γ '' Ioo u₂ β, mem_map.2 (mem_of_superset (Ioo_mem_nhdsLT (hlt u₂ hu₂))
      (subset_preimage_image _ _)), ?_⟩
    have key : ∀ u ∈ Ioo u₂ β, ∀ u' ∈ Ioo u₂ β, u ≤ u' → dist (γ u) (γ u') < ε :=
      fun u hu u' hu' huu' => by
        have h1 := hle u (hsub hu) u' (hsub hu') huu'
        have h2 := hle u₂ hu₂ u (hsub hu) hu.1.le
        have h3 : (γ u').1 ≤ τ := le_csSup hbdd ⟨u', hsub hu', rfl⟩
        have h0 := dist_nonneg (x := (γ u).2) (y := (γ u').2)
        have h0' := dist_nonneg (x := (γ u₂).2) (y := (γ u).2)
        rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
        exact max_lt (by linarith) (by linarith)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    rcases le_total u u' with huu' | huu'
    · exact key u hu u' hu' huu'
    · rw [dist_comm]; exact key u' hu' u hu huu'
  obtain ⟨t, ht⟩ := CompleteSpace.complete (hcauchy.map uniformContinuous_fst)
  have hle' : map Prod.snd (map γ (𝓝[<] β)) ≤ 𝓟 K := by
    rw [le_principal_iff, mem_map, mem_map]
    filter_upwards [Ioo_mem_nhdsLT (hlt u₁ hu₁)] with u hu
    exact hKmem u (Causal.Flat.Ioo_subset_of_isLUB hJc hβ hu₁ hu) hu.1.le
  obtain ⟨x, -, hx⟩ := hK _ (hcauchy.map uniformContinuous_snd) hle'
  exact ⟨(t, x), (tendsto_map'_iff.1 ht).prodMk_nhds (tendsto_map'_iff.1 hx)⟩

/-- **Past extension in an open set of a static spacetime.** A causal curve of `W` over a
bounded-below interval, with time bounded below, whose initial segment has its spatial part in a
complete set `K` and lies in a closed set `F ⊆ W`, is extensible in `W` at its past end. -/
theorem staticCausality_pastExtensible_of_tail [Causal.GeodesicSpace X]
    {W : TopologicalSpace.Opens (ℝ × X)} {J : Set ℝ}
    {γ : ℝ → ℝ × X} (hγ : (Causal.staticCausality X).CausalCurveIn W J γ) (hJ : BddBelow J)
    {A : ℝ} (hA : ∀ u ∈ J, A ≤ (γ u).1) {K : Set X} (hK : _root_.IsComplete K) {F : Set (ℝ × X)}
    (hF : IsClosed F) (hFW : F ⊆ W) {u₁ : ℝ} (hu₁ : u₁ ∈ J)
    (htail : ∀ u ∈ J, u ≤ u₁ → (γ u).2 ∈ K ∧ γ u ∈ F) :
    (Causal.staticCausality X).PastExtensible W J γ := by
  by_cases hmin : ∃ m, IsLeast J m
  · obtain ⟨m, hm⟩ := hmin
    exact Causal.Causality.pastExtensible_of_isLeast Causal.staticCausality.causallyArcConnected
      Causal.staticCausality.isCausal hγ hm
      (staticCausality_Jminus_ne_singleton_of_mem (hγ.mem hm.1))
  have hglb : IsGLB J (sInf J) := isGLB_csInf hγ.nonempty hJ
  have hαJ : sInf J ∉ J := fun hα => hmin ⟨_, hα, hglb.1⟩
  have hgt : ∀ u ∈ J, sInf J < u := fun u hu =>
    lt_of_le_of_ne (hglb.1 hu) fun he => hαJ (he ▸ hu)
  have hle : ∀ u ∈ J, ∀ u' ∈ J, u ≤ u' → dist (γ u).2 (γ u').2 ≤ (γ u').1 - (γ u).1 :=
    fun u hu u' hu' huu' => Causal.staticLe.dist_le (hγ.le_of_le hu hu' huu')
  obtain ⟨p, hp⟩ := static_exists_tendsto_nhdsGT hle hγ.ordConnected hglb hαJ hA hK hu₁
    fun u hu h => (htail u hu h).1
  have hpF : p ∈ F := by
    refine hF.mem_of_tendsto hp ?_
    filter_upwards [Ioo_mem_nhdsGT (hgt u₁ hu₁)] with u hu
    exact (htail u (Causal.Flat.Ioo_subset_of_isGLB hγ.ordConnected hglb hu₁ hu) hu.2.le).2
  have hpW : p ∈ W := hFW hpF
  exact Causal.Causality.pastExtensible_of_tendsto_opens
    Causal.staticCausality.isClosed_Jminus_top Causal.staticCausality.stronglyCausal
    Causal.staticCausality.causallyArcConnected Causal.staticCausality.isCausal hγ hpW hgt
    (Causal.Flat.ordConnected_insert_of_isGLB hγ.ordConnected hglb) hp
    (staticCausality_Jminus_ne_singleton_of_mem hpW)

/-- **Future extension in an open set of a static spacetime**, the twin of
`staticCausality_pastExtensible_of_tail`. -/
theorem staticCausality_futureExtensible_of_tail [Causal.GeodesicSpace X]
    {W : TopologicalSpace.Opens (ℝ × X)} {J : Set ℝ}
    {γ : ℝ → ℝ × X} (hγ : (Causal.staticCausality X).CausalCurveIn W J γ) (hJ : BddAbove J)
    {B : ℝ} (hB : ∀ u ∈ J, (γ u).1 ≤ B) {K : Set X} (hK : _root_.IsComplete K) {F : Set (ℝ × X)}
    (hF : IsClosed F) (hFW : F ⊆ W) {u₁ : ℝ} (hu₁ : u₁ ∈ J)
    (htail : ∀ u ∈ J, u₁ ≤ u → (γ u).2 ∈ K ∧ γ u ∈ F) :
    (Causal.staticCausality X).FutureExtensible W J γ := by
  by_cases hmax : ∃ m, IsGreatest J m
  · obtain ⟨m, hm⟩ := hmax
    exact Causal.Causality.futureExtensible_of_isGreatest
      Causal.staticCausality.causallyArcConnected Causal.staticCausality.isCausal hγ hm
      (staticCausality_Jplus_ne_singleton_of_mem (hγ.mem hm.1))
  have hlub : IsLUB J (sSup J) := isLUB_csSup hγ.nonempty hJ
  have hβJ : sSup J ∉ J := fun hβ => hmax ⟨_, hβ, hlub.1⟩
  have hlt : ∀ u ∈ J, u < sSup J := fun u hu =>
    lt_of_le_of_ne (hlub.1 hu) fun he => hβJ (he ▸ hu)
  have hle : ∀ u ∈ J, ∀ u' ∈ J, u ≤ u' → dist (γ u).2 (γ u').2 ≤ (γ u').1 - (γ u).1 :=
    fun u hu u' hu' huu' => Causal.staticLe.dist_le (hγ.le_of_le hu hu' huu')
  obtain ⟨p, hp⟩ := static_exists_tendsto_nhdsLT hle hγ.ordConnected hlub hβJ hB hK hu₁
    fun u hu h => (htail u hu h).1
  have hpF : p ∈ F := by
    refine hF.mem_of_tendsto hp ?_
    filter_upwards [Ioo_mem_nhdsLT (hlt u₁ hu₁)] with u hu
    exact (htail u (Causal.Flat.Ioo_subset_of_isLUB hγ.ordConnected hlub hu₁ hu) hu.1.le).2
  have hpW : p ∈ W := hFW hpF
  exact Causal.Causality.futureExtensible_of_tendsto_opens
    Causal.staticCausality.isClosed_Jplus_top Causal.staticCausality.stronglyCausal
    Causal.staticCausality.causallyArcConnected Causal.staticCausality.isCausal hγ hpW hlt
    (Causal.Flat.ordConnected_insert_of_isLUB hγ.ordConnected hlub) hp
    (staticCausality_Jplus_ne_singleton_of_mem hpW)

/-! ## 2. The domain `{-g(x) < t < f(x)}` and its slice `t = 0` -/

/-- **The static domain** `{(t, x) | -g(x) < t < f(x)}` of `ℝ × X`, `f, g` continuous (open). The
symmetric domain `{|t| < f(x)}` of the note is `staticDomain f f`. -/
def staticDomain (g f : X → ℝ) (hg : Continuous g) (hf : Continuous f) :
    TopologicalSpace.Opens (ℝ × X) :=
  ⟨{p | -g p.2 < p.1 ∧ p.1 < f p.2},
    (isOpen_lt (hg.comp continuous_snd).neg continuous_fst).inter
      (isOpen_lt continuous_fst (hf.comp continuous_snd))⟩

theorem mem_staticDomain {g f : X → ℝ} {hg : Continuous g} {hf : Continuous f} {p : ℝ × X} :
    p ∈ staticDomain g f hg hf ↔ -g p.2 < p.1 ∧ p.1 < f p.2 := Iff.rfl

/-- `p ∈ staticDomain f f ↔ |t| < f(x)`. -/
theorem mem_staticDomain_self_iff {f : X → ℝ} {hf : Continuous f} {p : ℝ × X} :
    p ∈ staticDomain f f hf hf ↔ |p.1| < f p.2 := by
  rw [mem_staticDomain, abs_lt]

/-- **The slice `t = 0` is a Cauchy surface of the static domain `{-g(x) < t < f(x)}`**
(lean-causal's `IsCauchySurfaceOn`: every inextensible causal curve of the domain meets it exactly
once), for `f, g` 1-Lipschitz with complete superlevel sets `{f ≥ c}`, `{g ≥ c}` (`c > 0`) and
positive at the same points. -/
theorem isCauchySurfaceOn_staticDomain [Causal.GeodesicSpace X] {g f : X → ℝ}
    (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f) (hfg : ∀ x, 0 < f x ↔ 0 < g x)
    (hcg : ∀ c : ℝ, 0 < c → _root_.IsComplete {x | c ≤ g x})
    (hcf : ∀ c : ℝ, 0 < c → _root_.IsComplete {x | c ≤ f x}) :
    (Causal.staticCausality X).IsCauchySurfaceOn (staticDomain g f hg.continuous hf.continuous)
      {p | p.1 = 0} := by
  intro I γ hγ
  obtain ⟨hpi, hfi⟩ := Causal.Causality.inextensible_iff.1 hγ
  have hLf : ∀ x y, f y - dist x y ≤ f x := fun x y => by
    have := hf.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    linarith [neg_abs_le (f x - f y)]
  have hLg : ∀ x y, g y - dist x y ≤ g x := fun x y => by
    have := hg.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    linarith [neg_abs_le (g x - g y)]
  have hle : ∀ {s s' : ℝ}, s ∈ I → s' ∈ I → s ≤ s' →
      dist (γ s).2 (γ s').2 ≤ (γ s').1 - (γ s).1 :=
    fun hs hs' h => Causal.staticLe.dist_le (hγ.1.le_of_le hs hs' h)
  have hmemW : ∀ {s : ℝ}, s ∈ I → -g (γ s).2 < (γ s).1 ∧ (γ s).1 < f (γ s).2 :=
    fun hs => hγ.1.mem hs
  -- some time is `≥ 0`: otherwise the curve converges at its future end inside the domain
  have hup : ∃ s ∈ I, 0 ≤ (γ s).1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀⟩ := hγ.1.nonempty
    obtain ⟨hd, hsub, htan, -, hfut⟩ := hfi.1.arctanReparam
    set c := g (γ s₀).2 + (γ s₀).1 with hc
    have hc0 : 0 < c := by linarith [(hmemW hs₀).1]
    refine hfi.2 (hfut (staticCausality_futureExtensible_of_tail hd
      ⟨π / 2, fun u hu => (hsub hu).2.le⟩ (B := 0) (fun u hu => (hcon _ (htan u hu)).le)
      (hcg c hc0) (F := {q | c ≤ g q.2 + q.1} ∩ {q | q.1 ≤ 0})
      ((isClosed_le continuous_const ((hg.continuous.comp continuous_snd).add continuous_fst)).inter
        (isClosed_le continuous_fst continuous_const)) ?_ (u₁ := Real.arctan s₀)
      ⟨s₀, hs₀, rfl⟩ ?_))
    · rintro q ⟨h1, h2⟩
      have hq : 0 < g q.2 := by simp only [mem_setOf_eq] at h1 h2; linarith
      have hq' := (hfg q.2).2 hq
      simp only [mem_setOf_eq] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · intro u hu hu₁
      have hs := htan u hu
      have hss : s₀ ≤ Real.tan u := by
        rw [← Real.arctan_strictMono.le_iff_le, Real.arctan_tan (hsub hu).1 (hsub hu).2]
        exact hu₁
      have h1 := hle hs₀ hs hss
      have h2 := hLg (γ (Real.tan u)).2 (γ s₀).2
      have h3 := hcon _ hs
      rw [dist_comm] at h2
      simp only [Function.comp_apply, mem_setOf_eq, mem_inter_iff]
      exact ⟨by linarith, by linarith, h3.le⟩
  -- some time is `≤ 0`: otherwise the curve converges at its past end inside the domain
  have hdown : ∃ s ∈ I, (γ s).1 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀⟩ := hγ.1.nonempty
    obtain ⟨hd, hsub, htan, hpast, -⟩ := hpi.1.arctanReparam
    set c := f (γ s₀).2 - (γ s₀).1 with hc
    have hc0 : 0 < c := by linarith [(hmemW hs₀).2]
    refine hpi.2 (hpast (staticCausality_pastExtensible_of_tail hd
      ⟨-(π / 2), fun u hu => (hsub hu).1.le⟩ (A := 0) (fun u hu => (hcon _ (htan u hu)).le)
      (hcf c hc0) (F := {q | c ≤ f q.2 - q.1} ∩ {q | 0 ≤ q.1})
      ((isClosed_le continuous_const ((hf.continuous.comp continuous_snd).sub continuous_fst)).inter
        (isClosed_le continuous_const continuous_fst)) ?_ (u₁ := Real.arctan s₀)
      ⟨s₀, hs₀, rfl⟩ ?_))
    · rintro q ⟨h1, h2⟩
      have hq : 0 < f q.2 := by simp only [mem_setOf_eq] at h1 h2; linarith
      have hq' := (hfg q.2).1 hq
      simp only [mem_setOf_eq] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · intro u hu hu₁
      have hs := htan u hu
      have hss : Real.tan u ≤ s₀ := by
        rw [← Real.arctan_strictMono.le_iff_le, Real.arctan_tan (hsub hu).1 (hsub hu).2]
        exact hu₁
      have h1 := hle hs hs₀ hss
      have h2 := hLf (γ (Real.tan u)).2 (γ s₀).2
      have h3 := hcon _ hs
      simp only [Function.comp_apply, mem_setOf_eq, mem_inter_iff]
      exact ⟨by linarith, by linarith, h3.le⟩
  obtain ⟨s₂, hs₂, h₂⟩ := hup
  obtain ⟨s₁, hs₁, h₁⟩ := hdown
  have huniq : ∀ s ∈ I, ∀ s' ∈ I, (γ s).1 = 0 → (γ s').1 = 0 → γ s = γ s' := by
    intro s hs s' hs' h h'
    rcases le_total s s' with hss | hss
    · exact Causal.staticLe.eq_of_fst_eq (hγ.1.le_of_le hs hs' hss) (h.trans h'.symm)
    · exact (Causal.staticLe.eq_of_fst_eq (hγ.1.le_of_le hs' hs hss) (h'.trans h.symm)).symm
  have hex : ∃ s ∈ I, (γ s).1 = 0 := by
    rcases le_total s₁ s₂ with h12 | h12
    · have hsub : Icc s₁ s₂ ⊆ I := hγ.1.ordConnected.out hs₁ hs₂
      have hcont : ContinuousOn (fun s => (γ s).1) (Icc s₁ s₂) :=
        continuous_fst.comp_continuousOn (hγ.1.continuousOn_Icc hs₁ hs₂)
      obtain ⟨s, hs, hst⟩ := intermediate_value_Icc h12 hcont ⟨h₁, h₂⟩
      exact ⟨s, hsub hs, hst⟩
    · have := hle hs₂ hs₁ h12
      have h0 := dist_nonneg (x := (γ s₂).2) (y := (γ s₁).2)
      exact ⟨s₁, hs₁, le_antisymm h₁ (by linarith)⟩
  obtain ⟨s, hs, hsc⟩ := hex
  refine ⟨γ s, ⟨⟨s, hs, rfl⟩, hsc⟩, ?_⟩
  rintro _ ⟨⟨s', hs', rfl⟩, hs'c⟩
  exact huniq s' hs' s hs hs'c hsc

/-- **The note's form (N21 § 2): the slice `t = 0` is a Cauchy surface of `{|t| < f(x)}`**, `f`
1-Lipschitz with complete superlevel sets `{f ≥ c}`, `c > 0`. -/
theorem isCauchySurfaceOn_staticDomain_self [Causal.GeodesicSpace X] {f : X → ℝ}
    (hf : LipschitzWith 1 f)
    (hcf : ∀ c : ℝ, 0 < c → _root_.IsComplete {x | c ≤ f x}) :
    (Causal.staticCausality X).IsCauchySurfaceOn (staticDomain f f hf.continuous hf.continuous)
      {p | p.1 = 0} :=
  isCauchySurfaceOn_staticDomain hf hf (fun _ => Iff.rfl) hcf hcf

/-- **Every slice `t = c` is acausal** in the static spacetime (in `⊤`, hence in every open set). -/
theorem staticCausality_isAcausal_slice [Causal.GeodesicSpace X] (c : ℝ) :
    (Causal.staticCausality X).IsAcausal {p | p.1 = c} :=
  fun _ hx _ hy h => Causal.staticLe.eq_of_fst_eq h (hx.trans hy.symm)

/-- **Every slice `t = c` is relationally acausal and achronal in every open set `W`**: two of its
points related by `≤_W` are equal, and none is related by `≪_W`. -/
theorem staticCausality_slice_acausal_achronal [Causal.GeodesicSpace X]
    (W : TopologicalSpace.Opens (ℝ × X)) (c : ℝ)
    {p q : ℝ × X} (hp : p.1 = c) (hq : q.1 = c) :
    ((Causal.staticCausality X).le W p q → p = q) ∧ ¬ (Causal.staticCausality X).lt W p q := by
  refine ⟨fun h => Causal.staticLe.eq_of_fst_eq h (hp.trans hq.symm), fun h => ?_⟩
  have h1 := Causal.staticLt.dist_lt h
  rw [hp, hq, sub_self] at h1
  linarith [dist_nonneg (x := p.2) (y := q.2)]

/-- In a complete space, every superlevel set of a continuous function is complete. -/
theorem isComplete_superlevel_of_completeSpace [CompleteSpace X] {f : X → ℝ} (hf : Continuous f)
    (c : ℝ) : _root_.IsComplete {x | c ≤ f x} :=
  (isClosed_le continuous_const hf).isComplete

end Static

/-! ## 3. Instances of the static lemma -/

/-- **Instance (the slab)**: `f ≡ 1` on the Euclidean plane; the slice `t = 0` is a Cauchy surface
of `{|t| < 1}`. -/
theorem isCauchySurfaceOn_staticDomain_slab :
    (Causal.staticCausality (EuclideanSpace ℝ (Fin 2))).IsCauchySurfaceOn
      (staticDomain (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) continuous_const continuous_const)
      {p | p.1 = 0} :=
  isCauchySurfaceOn_staticDomain_self ((LipschitzWith.const 1).weaken zero_le_one)
    fun c _ => isComplete_superlevel_of_completeSpace continuous_const c

/-- **Instance (an asymmetric slab)**: `g ≡ 1`, `f ≡ 2` on the Euclidean plane, an instance of
every hypothesis of `isCauchySurfaceOn_staticDomain` with `f ≠ g`; the slice `t = 0` is a Cauchy
surface of `{-1 < t < 2}`. -/
theorem isCauchySurfaceOn_staticDomain_asymmetric :
    (Causal.staticCausality (EuclideanSpace ℝ (Fin 2))).IsCauchySurfaceOn
      (staticDomain (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ)) continuous_const continuous_const)
      {p | p.1 = 0} :=
  isCauchySurfaceOn_staticDomain ((LipschitzWith.const 1).weaken zero_le_one)
    ((LipschitzWith.const 2).weaken zero_le_one) (fun _ => by norm_num)
    (fun c _ => isComplete_superlevel_of_completeSpace continuous_const c)
    (fun c _ => isComplete_superlevel_of_completeSpace continuous_const c)

/-- **Instance (the diamond)**: `f = 1 − ‖x‖` on the Euclidean plane; the slice `t = 0` is a Cauchy
surface of the diamond `{|t| + ‖x‖ < 1}`. -/
theorem isCauchySurfaceOn_staticDomain_diamond :
    (Causal.staticCausality (EuclideanSpace ℝ (Fin 2))).IsCauchySurfaceOn
      (staticDomain (fun x => 1 - ‖x‖) (fun x => 1 - ‖x‖) (by fun_prop) (by fun_prop))
      {p | p.1 = 0} := by
  have hL : LipschitzWith 1 fun x : EuclideanSpace ℝ (Fin 2) => 1 - ‖x‖ :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm,
        show 1 - ‖x‖ - (1 - ‖y‖) = ‖y‖ - ‖x‖ by ring, abs_sub_comm]
      exact abs_norm_sub_norm_le x y
  exact isCauchySurfaceOn_staticDomain_self hL
    fun c _ => isComplete_superlevel_of_completeSpace hL.continuous c

/-! ## 4. `ũAdS₃`: the slice `θ = 0` is a Cauchy surface of `{|θ| + d(Y, Y₀) < π/2}` -/

/-- The superlevel sets of `π/2 − d(·, Y₀)` on the gnomonic hemisphere are complete: for `c > 0`,
`{y | d(y, Y₀) ≤ π/2 − c}` is a closed round ball of radius `< π/2`, compact (its gnomonic
coordinate is bounded by `1/cos(π/2 − c)`). -/
theorem AdSHemi.isComplete_superlevel_pole {d : ℕ} {c : ℝ} (hc : 0 < c) :
    _root_.IsComplete {y : AdSHemi d | c ≤ π / 2 - dist y (AdSHemi.of 0)} := by
  set r := π / 2 - c with hr
  have hS : IsClosed {y : AdSHemi d | c ≤ π / 2 - dist y (AdSHemi.of 0)} :=
    isClosed_le continuous_const (continuous_const.sub (continuous_id.dist continuous_const))
  have hsub : {y : AdSHemi d | c ≤ π / 2 - dist y (AdSHemi.of 0)} ⊆
      AdSHemi.of '' Metric.closedBall 0 (Real.cos r)⁻¹ := by
    intro y hy
    simp only [mem_setOf_eq] at hy
    have hδ0 := dist_nonneg (x := y) (y := AdSHemi.of 0)
    have hδr : dist y (AdSHemi.of 0) ≤ r := by linarith
    have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    have hcd : Real.cos r ≤ Real.cos (dist y (AdSHemi.of 0)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [pi_pos]) hδr
    have he : Real.cos (dist y (AdSHemi.of 0)) = (adsRad y.coord)⁻¹ := by
      have := cos_adsSphDist_adsCentre (d := d) 0 (AdSCover.mk 0 y.coord)
      rw [dist_comm, AdSHemi.dist_eq]
      exact this
    rw [he] at hcd
    have hR : adsRad y.coord ≤ (Real.cos r)⁻¹ := (le_inv_comm₀ hcos (adsRad_pos _)).1 hcd
    have hn : ‖y.coord‖ ≤ adsRad y.coord := by
      have := Real.abs_le_sqrt (x := ‖y.coord‖) (y := 1 + ‖y.coord‖ ^ 2) (by linarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    exact ⟨y.coord, mem_closedBall_zero_iff.2 (hn.trans hR), rfl⟩
  exact (((isCompact_closedBall _ _).image AdSHemi.continuous_of).of_isClosed_subset hS
    hsub).isComplete

/-- The 1-Lipschitz function `π/2 − d(·, Y₀)` on the gnomonic hemisphere. -/
theorem AdSHemi.lipschitzWith_pole {d : ℕ} :
    LipschitzWith 1 fun y : AdSHemi d => π / 2 - dist y (AdSHemi.of 0) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq,
      show π / 2 - dist x (AdSHemi.of 0) - (π / 2 - dist y (AdSHemi.of 0)) =
        dist y (AdSHemi.of 0) - dist x (AdSHemi.of 0) by ring, dist_comm x y]
    exact abs_dist_sub_le _ _ _

/-- **The domain `{|θ| + d(Y, Y₀) < π/2}` of `ũAdS₃`** (`Y₀` the pole over `y = 0`): the domain
of dependence of the slice `θ = 0` (N21 § 2). -/
def adsStaticDomain : TopologicalSpace.Opens (AdSCover 2) :=
  ⟨{z | |z.angle| + adsSphDist (adsCentre 0) z < π / 2},
    isOpen_lt ((continuous_abs.comp AdSCover.continuous_angle).add
      (continuous_adsSphDist_right _)) continuous_const⟩

theorem mem_adsStaticDomain {z : AdSCover 2} :
    z ∈ adsStaticDomain ↔ |z.angle| + adsSphDist (adsCentre 0) z < π / 2 := Iff.rfl

/-- `ũAdS₃ ≅ ℝ × H` as a causal isomorphism (lean-causal's `IsCausalIso`), from the relational
identification `adsCoverCausality_iff_static`. -/
theorem isCausalIso_adsStaticHomeo :
    Causal.IsCausalIso adsCoverCausality (Causal.staticCausality (AdSHemi 2)) adsStaticHomeo :=
  Causal.isCausalIso_iff.2 adsCoverCausality_iff_static

/-- **The slice `θ = 0` of `ũAdS₃` is a Cauchy surface of `{|θ| + d(Y, Y₀) < π/2}`**
(lean-causal's `IsCauchySurfaceOn`, for `adsCoverCausality`). -/
theorem adsCoverCausality_isCauchySurfaceOn_adsStaticDomain :
    adsCoverCausality.IsCauchySurfaceOn adsStaticDomain {z | z.angle = 0} := by
  rw [isCausalIso_adsStaticHomeo.isCauchySurfaceOn_image_iff]
  have hL := AdSHemi.lipschitzWith_pole (d := 2)
  have hW : adsStaticHomeo.opensCongr adsStaticDomain =
      staticDomain _ _ hL.continuous hL.continuous := by
    ext p
    rw [SetLike.mem_coe, SetLike.mem_coe, ← adsStaticHomeo.apply_symm_apply p,
      Causal.mem_opensCongr, mem_staticDomain_self_iff, adsStaticHomeo.apply_symm_apply p,
      mem_adsStaticDomain]
    have hd : adsSphDist (adsCentre 0) (adsStaticHomeo.symm p) = dist p.2 (AdSHemi.of 0) := by
      rw [dist_comm, AdSHemi.dist_eq]
      rfl
    rw [hd]
    simp only [adsStaticHomeo_symm_apply, AdSCover.angle_mk]
    constructor <;> intro h <;> linarith
  have hS : adsStaticHomeo '' {z : AdSCover 2 | z.angle = 0} = {p | p.1 = 0} := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hp
      exact ⟨adsStaticHomeo.symm p, hp, adsStaticHomeo.apply_symm_apply p⟩
  rw [hW, hS]
  exact isCauchySurfaceOn_staticDomain_self hL fun _ hc => AdSHemi.isComplete_superlevel_pole hc

end GX
