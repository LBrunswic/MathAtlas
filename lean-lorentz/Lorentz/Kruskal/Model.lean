import Lorentz.Kruskal.Regions
import Lorentz.LipschitzPushUp

/-!
# The maximal Schwarzschild spacetime `(M_max, g_max)`

Programme target T-loc-schwarzschild-plane, with a part of T-loc-schwarzschild-model (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 5. Source: Sbierski, arXiv 1507.00601, § 4.1
(`InexSchwarzschild2.tex:670–752`). **No label is marked**: § 4.1 has no ledger row.

> […] define `\Mmax := H × S^{d-1}` […] `\gmax = - 2r₊/((d-2) F̃′(r)) (du ⊗ dv + dv ⊗ du) + r² γ̊`. The time orientation is fixed by stipulating that `∂_u + ∂_v` is future pointing. […] `H` can again be
> partitioned into four regions `I - IV` […] such that `I` and `IV` are isometric to `(\Mext, \gext)`, and `II` and `III` are isometric to `(\Mint, \gint)`. (`:748–752`)

* **`Maximal d m c`**, **`maxMetric`**, **`maxTime`**: the warped product of the plane `H` with `S^{d-1}`; `maxMetric_form`, the printed formula. `maximal_spacetime`: connected, Hausdorff, second countable, of dimension
  `d + 1`, with a smooth metric; causally arc-connected, causal, with chronal neighbours and push-up.
* **`maxExt : M_ext → M_max`**, **`maxInt : M_int → M_max`**: isometric, preserving the time orientation, onto the regions I and II. `maxSwap`, `maxNeg`: the isometries `(u, v) ↦ (v, u)`, which preserves the time
  orientation, and `(u, v) ↦ (-u, -v)`, which reverses it.
* **The four regions**: `maxExt_isCkExtension`, `maxInt_isCkExtension`, `swapExt_isCkExtension` (region IV), `negInt_isCkExtension` (region III): each is a C^∞-extension of `M_ext` or `M_int` in the sense of Definition 2.15,
  with `M_max` as the larger manifold; the images are `range_maxExt`, …. In ETT's sense, for I, II and IV: `max_isSpacetimeExtension`.
* `max_lt_of_lt`: `u` and `v` increase strictly along `≪` in `M_max` (`:800`). The end of a future inextendible timelike curve is in `Kruskal/Cases.lean`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `r^*` normalised by `c > r₊`, or by (RStar) for `d = 3` | ⚠ weakened: any `c ≥ 0` |

## SCOPE (disclosed)

* The metric is C^∞ here; the paper says analytic. That it is Ricci-flat, or that `M_max` is maximal in any sense, is not here.
* Two normalisations `c`, `c'` give isometric manifolds, by `(u, v) ↦ (λu, λv)`; not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m c : ℝ)

/-- **The manifold `M_max = H × S^{d-1}`**, its points written `((u, v), θ)`. -/
abbrev Maximal : Type := kruskalPlane d m c × Sph d

variable {d m c} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] (hc : 0 ≤ c)

include hc in
theorem continuous_kruskalR : Continuous fun p : kruskalPlane d m c ↦ kruskalR d m c p.1 := continuousOn_iff_continuous_restrict.1 (contDiffOn_kruskalR hc).continuousOn

/-- **The metric `g_max`** (`:750`). -/
def maxMetric : Metric (Model d) (Maximal d m c) :=
  WarpedProduct.warpedMetric (kruskalMetric hc) (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)) (fun p ↦ kruskalR d m c p.1) (continuous_kruskalR hc)
    fun p ↦ kruskalR_pos hc p.2

/-- **The time orientation of `M_max`: `∂_u + ∂_v` is future-directed.** -/
def maxTime : TimeOrientation (maxMetric (d := d) (m := m) hc) := WarpedProduct.warpedTime _ _ _ (kruskalTime hc)

/-- `g_max = -(2r₊/((d-2) F̃′(r))) (du ⊗ dv + dv ⊗ du) + r² γ̊`. -/
theorem maxMetric_form (x : Maximal d m c) (v w : Model d) : (maxMetric hc).form x v w =
    -(2 * rPlus d m / (((d : ℝ) - 2) * deriv (tildeF d m c) (kruskalR d m c x.1.1))) * (v.1.1 * w.1.2 + v.1.2 * w.1.1) + kruskalR d m c x.1.1 ^ 2 * sphForm d x.2 v.2 w.2 := rfl

/-- **`g_max` is smooth**, across the horizon. -/
theorem maxMetric_isCkMetric : (maxMetric (d := d) (m := m) hc).IsCkMetric ∞ :=
  WarpedProduct.warpedMetric_isCkMetric _ _ (kruskalMetric_isCkMetric hc) (WarpedProduct.isCkForm_roundMetric ∞)
    fun p ↦ contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2 ((contDiffOn_kruskalR hc).contDiffAt ((kruskalPlane d m c).isOpen.mem_nhds p.2)))

/-- `M_max` is causal. -/
theorem maxTime_isCausal : (maxTime (d := d) (m := m) hc).causality.IsCausal := WarpedProduct.isCausal (kruskalTime_isCausal hc)

/-- **`u` and `v` increase strictly along `≪` in `M_max`** (`:800`), in every open set. -/
theorem max_lt_of_lt {U : Opens (Maximal d m c)} {x y : Maximal d m c} (hxy : (maxTime hc).causality.lt U x y) : x.1.1.1 < y.1.1.1 ∧ x.1.1.2 < y.1.1.2 :=
  kruskal_lt_of_lt hc (WarpedProduct.lt_fst hxy)

/-- **`M_max`** is a smooth manifold of dimension `d + 1`, Hausdorff, second countable and connected, with a smooth metric; its causality is causally arc-connected, causal, has chronal neighbours
and push-up. -/
theorem maximal_spacetime : IsManifold 𝓘(ℝ, Model d) ω (Maximal d m c) ∧ finrank ℝ (Model d) = d + 1 ∧ T2Space (Maximal d m c) ∧ SecondCountableTopology (Maximal d m c) ∧
    ConnectedSpace (Maximal d m c) ∧ (maxMetric (d := d) (m := m) hc).IsCkMetric ∞ ∧ (maxTime (d := d) (m := m) hc).causality.CausallyArcConnected ∧
      (maxTime (d := d) (m := m) hc).causality.IsCausal ∧ (maxTime (d := d) (m := m) hc).causality.ChronalNeighbours ∧ (maxTime (d := d) (m := m) hc).causality.PushUp :=
  ⟨inferInstance, finrank_model d, inferInstance, inferInstance, inferInstance, maxMetric_isCkMetric hc, (maxTime hc).causality_causallyArcConnected, maxTime_isCausal hc,
    (maxTime hc).causality_chronalNeighbours, (((maxMetric_isCkMetric hc).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).causality_pushUp _ le_rfl).2.1⟩

/-! ### The maps of the regions -/

private theorem id_isometric (q : Sph d) (v w : TangentSpace (𝓡 (d - 1)) q) :
    (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)).inner (id q) (mfderiv (𝓡 (d - 1)) (𝓡 (d - 1)) (id : Sph d → Sph d) q v) (mfderiv (𝓡 (d - 1)) (𝓡 (d - 1)) (id : Sph d → Sph d) q w) =
      (WarpedProduct.roundMetric (EuclideanSpace ℝ (Fin d)) (d - 1)).inner q v w := by
  rw [mfderiv_id]; rfl

/-- **`M_ext → M_max`**, `(t, r, θ) ↦ (u, v, θ)`. -/
def maxExt : Exterior d m → Maximal d m c := Prod.map (extKruskal hc) id

/-- **`M_int → M_max`**, `(t, r, θ) ↦ (u, v, θ)`. -/
def maxInt : Interior d m → Maximal d m c := Prod.map (intKruskal hc) id

variable (d m c) in
/-- `(u, v, θ) ↦ (v, u, θ)`. -/
def maxSwap : Maximal d m c ≃ₜ Maximal d m c := (kruskalSwap d m c).prodCongr (Homeomorph.refl _)

variable (d m c) in
/-- `(u, v, θ) ↦ (-u, -v, θ)`. -/
def maxNeg : Maximal d m c ≃ₜ Maximal d m c := (kruskalNeg d m c).prodCongr (Homeomorph.refl _)

theorem maxExt_isIsometricMap : (extMetric d m).IsIsometricMap (maxMetric hc) (maxExt hc) :=
  WarpedProduct.isIsometricMap_prodMap_of_base (extKruskal_isIsometricMap hc) (fun p ↦ kruskalR_kruskalUV hc (ext_radius_pos p) (ne_of_gt p.2)) contMDiff_id id_isometric

theorem maxInt_isIsometricMap : (intMetric d m).IsIsometricMap (maxMetric hc) (maxInt hc) :=
  WarpedProduct.isIsometricMap_prodMap_of_base (intKruskal_isIsometricMap hc) (fun p ↦ kruskalR_kruskalUV hc p.2.1 p.2.2.ne) contMDiff_id id_isometric

theorem maxSwap_isIsometricMap : (maxMetric (d := d) (m := m) hc).IsIsometricMap (maxMetric hc) (maxSwap d m c) :=
  WarpedProduct.isIsometricMap_prodMap_of_base (kruskalSwap_isIsometricMap hc) (fun p ↦ kruskalR_swap p.1) contMDiff_id id_isometric

theorem maxNeg_isIsometricMap : (maxMetric (d := d) (m := m) hc).IsIsometricMap (maxMetric hc) (maxNeg d m c) :=
  WarpedProduct.isIsometricMap_prodMap_of_base (kruskalNeg_isIsometricMap hc) (fun p ↦ kruskalR_neg p.1) contMDiff_id id_isometric

/-- **`M_ext → M_max` preserves the time orientation.** -/
theorem maxExt_preserves : (extTime d m).PreservesTimeOrientation (maxTime hc) (maxExt hc) :=
  WarpedProduct.preserves_prodMap_of_base (extKruskal_isIsometricMap hc).contMDiff contMDiff_id (extKruskal_preserves hc)

/-- **`M_int → M_max` preserves the time orientation.** -/
theorem maxInt_preserves : (intTime d m).PreservesTimeOrientation (maxTime hc) (maxInt hc) :=
  WarpedProduct.preserves_prodMap_of_base (intKruskal_isIsometricMap hc).contMDiff contMDiff_id (intKruskal_preserves hc)

/-- **`(u, v) ↦ (v, u)` preserves the time orientation of `M_max`.** -/
theorem maxSwap_preserves : (maxTime (d := d) (m := m) hc).PreservesTimeOrientation (maxTime hc) (maxSwap d m c) :=
  WarpedProduct.preserves_prodMap_of_base (kruskalSwap_isIsometricMap hc).contMDiff contMDiff_id (kruskalSwap_preserves hc)

/-- **`(u, v) ↦ (-u, -v)` reverses the time orientation of `M_max`.** -/
theorem maxNeg_reverses : (maxTime (d := d) (m := m) hc).PreservesTimeOrientation (maxTime hc).reverse (maxNeg d m c) :=
  WarpedProduct.warpedTime_reverse_preserves (WarpedProduct.preserves_prodMap_of_base (kruskalNeg_isIsometricMap hc).contMDiff contMDiff_id (kruskalNeg_reverses hc))

/-- **Region IV with the time orientation of the exterior**, by `(t, r) ↦ (v, u)`. -/
theorem swapExt_preserves : (extTime d m).PreservesTimeOrientation (maxTime hc) (maxSwap d m c ∘ maxExt hc) :=
  (maxSwap_preserves hc).comp (maxExt_preserves hc) (maxSwap_isIsometricMap hc) (maxExt_isIsometricMap hc)

/-- **The printed identification of region IV**, the inverse of `(t, r) ↦ (-u, -v)`, reverses the time orientation (`:721` says that it preserves it). -/
theorem negExt_reverses : (extTime d m).PreservesTimeOrientation (maxTime hc).reverse (maxNeg d m c ∘ maxExt hc) :=
  (maxNeg_reverses hc).comp (maxExt_preserves hc) (maxNeg_isIsometricMap hc) (maxExt_isIsometricMap hc)

/-- **The printed identification of region III** reverses the time orientation. -/
theorem negInt_reverses : (intTime d m).PreservesTimeOrientation (maxTime hc).reverse (maxNeg d m c ∘ maxInt hc) :=
  (maxNeg_reverses hc).comp (maxInt_preserves hc) (maxNeg_isIsometricMap hc) (maxInt_isIsometricMap hc)

/-! ### Their images -/

omit hd hm in
private theorem range_lift {W : Type*} (ψ : W → kruskalPlane d m c) : range (Prod.map ψ (id : Sph d → Sph d)) = {x : Maximal d m c | x.1 ∈ range ψ} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩; exact ⟨(y, x.2), Prod.ext hy rfl⟩

/-- **The image of `M_ext` is region I.** -/
theorem range_maxExt : range (maxExt (d := d) (m := m) hc) = {x : Maximal d m c | x.1 ∈ regionI d m c} := by
  rw [maxExt, range_lift, range_extKruskal]; rfl

/-- **The image of `M_int` is region II.** -/
theorem range_maxInt : range (maxInt (d := d) (m := m) hc) = {x : Maximal d m c | x.1 ∈ regionII d m c} := by
  rw [maxInt, range_lift, range_intKruskal]; rfl

theorem range_swapExt : range (maxSwap d m c ∘ maxExt hc) = {x : Maximal d m c | x.1 ∈ regionIV d m c} := by
  have h : maxSwap d m c ∘ maxExt hc = Prod.map (kruskalSwap d m c ∘ extKruskal hc) id := rfl
  rw [h, range_lift, range_swapExtKruskal]; rfl

theorem range_negInt : range (maxNeg d m c ∘ maxInt hc) = {x : Maximal d m c | x.1 ∈ regionIII d m c} := by
  have h : maxNeg d m c ∘ maxInt hc = Prod.map (kruskalNeg d m c ∘ intKruskal hc) id := rfl
  rw [h, range_lift, range_negIntKruskal]; rfl

/-! ### `M_max` as an extension of the regions -/

omit hm in
theorem maximal_setting : IsSettingManifold (Model d) (Maximal d m c) :=
  ⟨inferInstance, inferInstance, inferInstance, by rw [finrank_model]; have := hd.out; omega⟩

omit hm in
theorem region_setting (W : Opens (ℝ × ℝ)) : IsSettingManifold (Model d) (W × Sph d) :=
  ⟨inferInstance, inferInstance, inferInstance, by rw [finrank_model]; have := hd.out; omega⟩

omit hm in
/-- The point of `M_max` with `u = v = 0`: it is in none of the regions. -/
theorem exists_origin (hm : 0 < m) : ∃ x : Maximal d m c, x.1.1 = 0 := by
  haveI : Fact (0 < m) := ⟨hm⟩
  obtain ⟨q⟩ := (inferInstance : Nonempty (Sph d))
  exact ⟨(⟨0, by rw [mem_kruskalPlane]; simpa using kruskalBound_pos (d := d) (m := m) (c := c)⟩, q), rfl⟩

private theorem isCkExtension_aux {W : Opens (ℝ × ℝ)} [ConnectedSpace W] {g : Metric (Model d) (W × Sph d)} (τ : TimeOrientation g) (hg : g.IsCkMetric ∞) {ψ : W → kruskalPlane d m c}
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ψ) (hinj : Function.Injective ψ) (hι : g.IsIsometricMap (maxMetric hc) (Prod.map ψ id)) (h0 : ∀ y, (ψ y).1 ≠ 0) :
    τ.IsCkExtension (maxMetric hc) ⊤ (Prod.map ψ id) where
  setting_source := region_setting W
  connected_source := inferInstance
  isCkMetric_source := hg
  setting := maximal_setting
  connected := inferInstance
  contMDiff := WarpedProduct.contMDiff_prodMk (hψ.comp WarpedProduct.contMDiff_fst) WarpedProduct.contMDiff_snd
  isEmbedding := (hι.isOpenEmbedding rfl (hinj.prodMap Function.injective_id)).isEmbedding
  val_mfderiv := hι.val_mfderiv
  range_ne_univ h := by
    obtain ⟨x, hx⟩ := exists_origin (d := d) (c := c) hm.out
    obtain ⟨y, hy⟩ := (h ▸ mem_univ x : x ∈ range (Prod.map ψ id))
    exact h0 y.1 (by rw [← hx, ← hy]; rfl)
  finrank_eq := rfl
  isCkMetric := maxMetric_isCkMetric hc

omit hd hm in
private theorem ne_zero_of_v {x : kruskalPlane d m c} (h : x.1.2 ≠ 0) : x.1 ≠ 0 := fun h' ↦ h (by rw [h']; rfl)

/-- **`M_max` is a smooth extension of `M_ext`** (Definition 2.15), by region I. -/
theorem maxExt_isCkExtension : (extTime d m).IsCkExtension (maxMetric hc) ⊤ (maxExt hc) :=
  isCkExtension_aux hc _ (extMetric_isCkMetric ∞) (contMDiff_extKruskal hc) (extKruskal_injective hc) (maxExt_isIsometricMap hc) fun p ↦ ne_zero_of_v (kruskalV_pos c p.1).ne'

/-- **`M_max` is a smooth extension of `M_int`**, by region II. -/
theorem maxInt_isCkExtension : (intTime d m).IsCkExtension (maxMetric hc) ⊤ (maxInt hc) :=
  isCkExtension_aux hc _ (intMetric_isCkMetric ∞) (contMDiff_intKruskal hc) (intKruskal_injective hc) (maxInt_isIsometricMap hc) fun p ↦ ne_zero_of_v (kruskalV_pos c p.1).ne'

/-- **`M_max` is a smooth extension of `M_ext`**, by region IV. -/
theorem swapExt_isCkExtension : (extTime d m).IsCkExtension (maxMetric hc) ⊤ (maxSwap d m c ∘ maxExt hc) :=
  isCkExtension_aux hc _ (extMetric_isCkMetric ∞) ((contMDiff_kruskalSwap ∞).comp (contMDiff_extKruskal hc)) ((kruskalSwap d m c).injective.comp (extKruskal_injective hc))
    ((maxSwap_isIsometricMap hc).comp (maxExt_isIsometricMap hc)) fun p h ↦ (kruskalV_pos (d := d) (m := m) c p.1).ne' (congrArg Prod.fst h)

/-- **`M_max` is a smooth extension of `M_int`**, by region III. -/
theorem negInt_isCkExtension : (intTime d m).IsCkExtension (maxMetric hc) ⊤ (maxNeg d m c ∘ maxInt hc) :=
  isCkExtension_aux hc _ (intMetric_isCkMetric ∞) ((contMDiff_kruskalNeg ∞).comp (contMDiff_intKruskal hc)) ((kruskalNeg d m c).injective.comp (intKruskal_injective hc))
    ((maxNeg_isIsometricMap hc).comp (maxInt_isIsometricMap hc)) fun p h ↦ (kruskalV_pos (d := d) (m := m) c p.1).ne' (neg_eq_zero.1 (congrArg Prod.snd h))

/-- **The regions I, II and IV as extensions of spacetimes in ETT's sense** (`Causal.IsSpacetimeExtension`): the causality of `M_ext` and `M_int` is that of the region, read on its open sets. -/
theorem max_isSpacetimeExtension : Causal.IsSpacetimeExtension (extTime d m).causality (maxTime hc).causality (maxExt hc) ∧
    Causal.IsSpacetimeExtension (intTime d m).causality (maxTime hc).causality (maxInt hc) ∧
      Causal.IsSpacetimeExtension (extTime d m).causality (maxTime hc).causality (maxSwap d m c ∘ maxExt hc) := by
  have h1 := maxExt_isCkExtension (d := d) (m := m) hc
  have h2 := maxInt_isCkExtension (d := d) (m := m) hc
  have h3 := swapExt_isCkExtension (d := d) (m := m) hc
  haveI := h1.connected_source.toNonempty
  haveI := h2.connected_source.toNonempty
  exact ⟨h1.isIsometricMap.isSpacetimeExtension rfl (maxExt_preserves hc) h1.isEmbedding.injective h1.range_ne_univ,
    h2.isIsometricMap.isSpacetimeExtension rfl (maxInt_preserves hc) h2.isEmbedding.injective h2.range_ne_univ,
    h3.isIsometricMap.isSpacetimeExtension rfl (swapExt_preserves hc) h3.isEmbedding.injective h3.range_ne_univ⟩

/-- **`v^*` on region I** (`:758–764`): `v^*` of the point of `M_ext` is `(2r₊/(d-2)) log v`, and `(t, r)` is given by (TFunction). -/
theorem vStar_maxExt (x : Exterior d m) : vStar d m c x.1.1 = 2 * rPlus d m / ((d : ℝ) - 2) * Real.log (maxExt hc x).1.1.2 ∧ kruskalInv d m c (maxExt hc x).1.1 = x.1.1 :=
  ⟨vStar_eq_log, kruskalInv_kruskalUV hc (ext_radius_pos x.1) (ne_of_gt x.1.2)⟩

end Schwarzschild

end Lorentz
