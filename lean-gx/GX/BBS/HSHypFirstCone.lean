import GX.BBS.HSHypComplete
import GX.BBS.HSConeRecut

/-!
# The horodiscs at a photon grow until the first cone point

Research target `T-bbs-hyp-first-cone` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 2, step 1), one step of a proof on paper of
`bbsprop:hypdegree0` (`papers/bbs/legacy/labeled/colI_v1.tex` l.1938–1944) which is not the printed one. **No label is marked** (SCOPE (a)).
0 `sorry`, standard axioms only.

> Let $C$ be a circle of photons in $\Sigma$, and $H$ the hyperbolic region adjacent to $C$.
> Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
> contained in the closure of $H$. Assume that $\bar{H}$ is not homeomorphic to the disk.
> Then, as a $\R\PP^1$-circle defined by the hyperbolic side, the circle $C$ is hyperbolic of degree 0. (l.1940–1943)

The step, from the note (`NOTES-3+1.md`, N65 § 2, step 1, a text of the planner and not of the paper):

> Fix a regular photon `z = E(a) ∈ Z` and a chart `e` at `z`, `p = e(z)`. For `c ∈ ]0, ∞]` let `B_c = {σ ∈ ℍ²_b : β_p(σ) < c}`. […] So either `c = ∞`, or some `X`
> with `β_p(X) = c` has `lim_X j = x ∈ H ∩ 𝒮`. In the second case `j` is injective on the geodesic `[X, p[`. […] `j` is then injective on a thin closed sector at `X`
> around `[X, p]`, continued a little beyond `∂ℍ²_b`.

## Main declarations

`A` is the HS-structure on `M`, `𝒮 = A.sing`, `b` a sign, `ℍ²_b = HS.piece 2 (hypPiece b)`, `∂ℍ²_b = HS.piece 2 (bdPiece b)`; an HS-map is `GX.HypExpDisc.IsHSMap`.

* **The theorem** `first_cone`: `H ∈ A.hypRegions b` with compact closure, `z ∈ closure H` a photon, `z ∉ 𝒮`, `e` a chart at `z`. Either (a) an HS-map `j` on `ℍ²_b` with values in
  `H ∖ 𝒮`, `j = e.symm` near `e z`; or (b) `IsFirstCone A H b e (e z) c j X x` for some `c`, `j`, `X`, `x`, clause by clause in the checklist. `IsFirstCone.no_full`: not both.
* **For the re-cut** `IsFirstCone.exists_isConeRecut`: in case (b), if a link of `x` has cone angle `≤ 2π`, the hypotheses of `GX.ConeRecut.exists_isConeRecut_of_ray` hold on an arc `I′` around the
  direction of `p`, of angle less than the cone angle and than any `ε > 0`, with `π/4 < t₁ < t₂ ≤ 3π/4`; so the re-cut structure. `exists_link`: `x` has a link, and every link of it is over a point of `ℍ²_b`.
* **The rays** (§ 1). `ray p σ s = [σ + s p]`: `gaugeSq_ray_lt`, the gauge at `p` decreases along it; `tendsto_ray`, it ends at `p`; `rayBall`, neighbourhoods star-shaped towards `p`.
* **HS-maps** (§ 2). `isHSMap_of_local`; `eventuallyEq_of_isPreconnected`, continuation along a connected set; `isHSMap_symm_smul`, `σ ↦ e.symm (G • σ)`; `exists_smul_of_eq`.
* **The largest continuation** (§ 3, § 4). `Continues A b p r e S k`: `S ⊆ ℍ²_b` open, star-shaped towards `p`, `k` an HS-map on `S` equal to `e.symm` near `p`. Two of them agree
  (`Continues.unique`), so there is a largest one (`exists_maximal`); if a point is missing there is one, `X`, of least gauge (`exists_first`); if the limit at `X` were regular the
  map would go on (`Continues.extend`). `exists_continuation`.
* **The geodesic** (§ 5). `gaugeSq_smul_ray_lt`, `eq_of_ray_eq`.
* **The sector** (§ 6, § 7). `exists_dir`, `pol_quarter`, `pol_eq_ray`: the geodesic in polar coordinates about `X`; `exists_rect`: near `X` the directions close to the one of `p` are in `B_c`;
  `exists_thin`.
* **Instances** (§ 9). `instance_hs2`: `HS²`, all the hypotheses, (a) and not (b). `instance_suspension`: the suspension of an elliptic circle of any cone angle `θ > 0`, both signs: all the hypotheses,
  not (a), and (b) with `x = p̄`; so, for `θ ≤ 2π`, all the hypotheses of `IsFirstCone.exists_isConeRecut`. `no_full_of_sector`.

## Hypothesis checklist

| roadmap (T-bbs-hyp-first-cone) | here |
|---|---|
| « `A : SingularHSStructure M`, `IsSingularHSSurface M A`, `H ∈ A.hypRegions b`, `closure H` compact » | ✓ carried; `M` not asked compact |
| « `z ∈ closure H` a photon outside `A.sing`, `e ∈ A.atlas` a chart at `z`, `p = e z` » | ✓ carried; that `p ∈ ∂ℍ²_b` is proved (`apply_mem_bd`) |
| cone angles, positivity, causality, degrees | no hypothesis; `≤ 2π` in `IsFirstCone.exists_isConeRecut` only |

| conclusion (b) | field of `IsFirstCone` |
|---|---|
| « `c > 0` », « `β(σ) = \|B(σ, p)\|/√(−Q(σ))` », « `B_c` » | `c_pos`, `gauge`, `gaugeDisc` (`gaugeDisc_eq`: it is `GX.HypComplete.horoball b p (c²)`) |
| « an HS-map `j` on `B_c` with values in `H ∖ A.sing`, equal to `e.symm` near `p` » | `hs`, `maps`, `near` |
| « a point `X ∈ ℍ²_b` with `β(X) = c` and `x ∈ H ∩ A.sing` with `j → x` at `X` within `B_c` » | `mem_hyp`, `gauge_eq`, `mem_sing`, `lim` |
| « `j` is injective on the geodesic from `X` to `p` » | `geodesic_subset`, `injOn_geodesic`, with `p` and without `X`, where `j` has only a limit; that limit is singular, so no value of `j` |
| « the map equal to `j` on `B_c` and to `e.symm` near `p` is an injective HS-map on the sector `S(I′, t₂)` » | `exists_sector`; it is the same `j`, and the sector is contained in `B_c ∪ {j = e.symm}` |
| « for some `I′` of angle less than the cone angle at `x` and some `t₂` with `π/4 < t₂ ≤ 3π/4` » | `exists_sector`: angle `< ε` for **every** `ε > 0`, for every frame `F` at `X` |

## SCOPE (disclosed)

* **(a) What is missing from `bbsprop:hypdegree0`.** Nothing is said here of a circle of photons, of its `ℝP¹`-structure or of its degree; the proposition is not stated. The case (a) gives, up to an element of `SO₀(1,2)`,
  the map that `GX.HypExpDisc.exp_disc` asks for, the case (b) the one of the re-cut; the induction on the cone points is in `GX.BBS.HSHypDegreeZero`.
* **(b) `near` is on a neighbourhood of `p` in `HS²`.** « Equal to `e.symm` near `p` » is an equality of functions near `p` in `HS²`, so also on `∂ℍ²_b` and a little beyond. It gives the form
  « within `ℍ²_b` » that `GX.HypExpDisc.IsSideMap.exists_smul_eqOn` asks.
* **(c) Not claimed**: that `j` is injective on `B_c`; that `X` is the only point of its horocycle with a singular limit (one is chosen); that `X`, `x`, `c` do not depend on the chart; where the
  sector goes beyond `∂ℍ²_b`, apart from its being regular; that `j(S(I′, t₂))` meets a given circle of photons only along `∂ℍ²_b`.
* **(d) The route is not quite the note's.** There is no supremum of `c`, no gluing of balls along the horocycle and no convexity: the largest continuation exists because two continuations over star-shaped sets
  agree along the rays to `p`, and `X` is a missing point of least gauge. On the geodesic the length is not used: with `g P₂ = P₁`, `|B(p, g(X + s p))|` does not decrease with `s`.
* **(e) `ray`** follows the half-line `σ + s p`, `s ≥ 0`, of `ℝ^{1,2}`, projected to `HS²`; `s` is not the arc length nor proportional to it; that these curves are the geodesics of `ℍ²` is their definition here (planes through `0`), no metric being defined.
* **(f)** Nothing printed is refuted, and OQ-175, OQ-176, OQ-179 and OQ-187, answered since (DEC-340, DEC-388), are not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSHypComplete` and `GX.BBS.HSConeRecut` (and through them `GX.BBS.HSHypExpDisc`);
lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX
open GX.HypExpDisc (IsHSMap isOpen_hyp closure_hyp)
open GX.HypComplete (gaugeSq gaugeSq_smul horoball continuousOn_gaugeSq)
open GX.ConeRecut (pol polVec hatVec dirVec sector)

namespace GX.HypFirstCone

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The rays of `ℍ²_b` that end at a point `p` of `∂ℍ²_b` -/

section Ray

variable {b : Bool} {p σ τ X : HS 2}

/-- **The point `[σ + s p]`**. For `σ ∈ ℍ²_b` and `p ∈ ∂ℍ²_b`, `s ↦ [σ + s p]`, `s ≥ 0`, is the half-geodesic from `σ` to `p`. -/
def ray (p σ : HS 2) (s : ℝ) : HS 2 := rayNormalize (HS.pole 2) ((σ : 𝕄) + s • (p : 𝕄))

theorem minkQ_bd (hp : p ∈ HS.piece 2 (bdPiece b)) : Causal.Flat.minkQ (p : 𝕄) = 0 := by
  cases b <;> exact hp.1

theorem minkB_neg (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) :
    Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) < 0 := by
  have h0 := raySphere_ne_zero p
  cases b
  · have h1 : Causal.Flat.IsFutureCausal (-(p : 𝕄)) :=
      ⟨by have := hp.2; simp only [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg]; exact hp.1.le⟩
    have h2 := Causal.Flat.minkB_neg_of_future h1 (neg_ne_zero.2 h0) (w := -(σ : 𝕄)) hσ
    rwa [Causal.Flat.minkB_neg_right, Causal.Flat.minkB_comm, Causal.Flat.minkB_neg_right, neg_neg,
      Causal.Flat.minkB_comm] at h2
  · exact Causal.Flat.minkB_neg_of_future ⟨hp.2.le, hp.1.le⟩ h0 hσ

theorem minkQ_add_smul (hp : p ∈ HS.piece 2 (bdPiece b)) (v : 𝕄) (s : ℝ) :
    Causal.Flat.minkQ (v + s • (p : 𝕄)) = Causal.Flat.minkQ v + 2 * s * Causal.Flat.minkB (p : 𝕄) v := by
  rw [Causal.Flat.minkQ_add, Causal.Flat.minkB_smul_right, Causal.Flat.minkQ_smul, minkQ_bd hp,
    Causal.Flat.minkB_comm]; ring

theorem minkB_add_smul (hp : p ∈ HS.piece 2 (bdPiece b)) (v : 𝕄) (s : ℝ) :
    Causal.Flat.minkB (p : 𝕄) (v + s • (p : 𝕄)) = Causal.Flat.minkB (p : 𝕄) v := by
  rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, minkQ_bd hp,
    mul_zero, add_zero]

theorem minkQ_ray_neg (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) {s : ℝ} (hs : 0 ≤ s) :
    Causal.Flat.minkQ ((σ : 𝕄) + s • (p : 𝕄)) < 0 := by
  rw [minkQ_add_smul hp]
  have h1 := minkQ_lt_zero_of_mem_hypPiece hσ
  have h2 := minkB_neg hp hσ
  nlinarith [mul_nonneg hs (neg_nonneg.2 h2.le)]

theorem add_ne_zero (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) {s : ℝ} (hs : 0 ≤ s) :
    (σ : 𝕄) + s • (p : 𝕄) ≠ 0 := fun h => by
  have := minkQ_ray_neg hp hσ hs
  rw [h, Causal.Flat.minkQ_zero] at this
  exact lt_irrefl _ this

theorem ray_zero (p σ : HS 2) : ray p σ 0 = σ := by
  rw [ray, zero_smul, add_zero, rayNormalize_raySphere]

theorem ray_mem (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) {s : ℝ} (hs : 0 ≤ s) :
    ray p σ s ∈ HS.piece 2 (hypPiece b) := by
  have h0 := add_ne_zero hp hσ hs
  have hn := inv_pos.2 (norm_pos_iff.2 h0)
  have hQ := minkQ_ray_neg hp hσ hs
  cases b
  · show Causal.Flat.IsFutureTimelike (-(ray p σ s : 𝕄))
    rw [ray, coe_rayNormalize _ h0, ← smul_neg, HS.isFutureTimelike_smul_iff hn]
    refine ⟨?_, by rwa [Causal.Flat.minkQ_neg]⟩
    have h1 : 0 < (-(σ : 𝕄)).1 := (show Causal.Flat.IsFutureTimelike _ from hσ).1
    have h2 := hp.2
    simp only [Prod.fst_neg, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 ⊢
    nlinarith
  · show Causal.Flat.IsFutureTimelike (ray p σ s : 𝕄)
    rw [ray, coe_rayNormalize _ h0, HS.isFutureTimelike_smul_iff hn]
    refine ⟨?_, hQ⟩
    have h1 : 0 < (σ : 𝕄).1 := (show Causal.Flat.IsFutureTimelike _ from hσ).1
    have h2 := hp.2
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith

/-- A further point of a ray is on the ray of a point of it. -/
theorem ray_ray (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) {s : ℝ} (hs : 0 ≤ s) {t : ℝ}
    (ht : s ≤ t) : ∃ r, 0 ≤ r ∧ ray p (ray p σ s) r = ray p σ t := by
  have h0 := add_ne_zero hp hσ hs
  have hn := norm_pos_iff.2 h0
  refine ⟨‖(σ : 𝕄) + s • (p : 𝕄)‖⁻¹ * (t - s), mul_nonneg (inv_nonneg.2 hn.le) (by linarith), ?_⟩
  have e : ((ray p σ s : HS 2) : 𝕄) + (‖(σ : 𝕄) + s • (p : 𝕄)‖⁻¹ * (t - s)) • (p : 𝕄) =
      ‖(σ : 𝕄) + s • (p : 𝕄)‖⁻¹ • ((σ : 𝕄) + t • (p : 𝕄)) := by
    rw [ray, coe_rayNormalize _ h0]; module
  rw [ray, e, rayNormalize_smul_of_pos _ (add_ne_zero hp hσ (hs.trans ht)) (inv_pos.2 hn), ray]

theorem gaugeSq_ray (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) {s : ℝ} (hs : 0 ≤ s) :
    gaugeSq p (ray p σ s : 𝕄) = Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) ^ 2 /
      (-Causal.Flat.minkQ (σ : 𝕄) + 2 * s * -Causal.Flat.minkB (p : 𝕄) (σ : 𝕄)) := by
  have h0 := add_ne_zero hp hσ hs
  rw [ray, coe_rayNormalize _ h0, gaugeSq_smul _ (inv_ne_zero (norm_ne_zero_iff.2 h0)), gaugeSq, minkB_add_smul hp,
    minkQ_add_smul hp]
  congr 1; ring

/-- **The gauge decreases along a ray to `p`.** -/
theorem gaugeSq_ray_lt (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) {s : ℝ} (hs : 0 < s) :
    gaugeSq p (ray p σ s : 𝕄) < gaugeSq p (σ : 𝕄) := by
  rw [gaugeSq_ray hp hσ hs.le, gaugeSq]
  have h1 := minkQ_lt_zero_of_mem_hypPiece hσ
  have h2 := minkB_neg hp hσ
  have h3 : 0 < s * -Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) := mul_pos hs (neg_pos.2 h2)
  exact div_lt_div_of_pos_left (sq_pos_of_neg h2) (by linarith) (by linarith)

theorem ray_mem_horoball (hp : p ∈ HS.piece 2 (bdPiece b)) {C : ℝ} (hσ : σ ∈ horoball b p C) {s : ℝ} (hs : 0 ≤ s) :
    ray p σ s ∈ horoball b p C := by
  refine ⟨ray_mem hp hσ.1 hs, ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · rw [ray_zero]; exact hσ.2
  · exact (gaugeSq_ray_lt hp hσ.1 hs).trans hσ.2

theorem continuousAt_ray {s : ℝ} (h0 : (σ : 𝕄) + s • (p : 𝕄) ≠ 0) :
    ContinuousAt (fun z : HS 2 × ℝ => ray p z.1 z.2) (σ, s) := by
  have hc : Continuous fun z : HS 2 × ℝ => (z.1 : 𝕄) + z.2 • (p : 𝕄) := by fun_prop
  exact ContinuousAt.comp (g := rayNormalize (HS.pole 2)) (f := fun z : HS 2 × ℝ => (z.1 : 𝕄) + z.2 • (p : 𝕄))
    (continuousAt_rayNormalize _ h0) hc.continuousAt

theorem continuousOn_ray (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) :
    ContinuousOn (ray p σ) (Ici 0) := fun _ hs =>
  (ContinuousAt.comp (g := fun z : HS 2 × ℝ => ray p z.1 z.2) (f := fun s : ℝ => (σ, s))
    (continuousAt_ray (add_ne_zero hp hσ hs)) (by fun_prop)).continuousWithinAt

/-- **Every ray ends at `p`.** -/
theorem tendsto_ray (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) :
    Tendsto (ray p σ) atTop (𝓝 p) := by
  have h1 : Tendsto (fun s : ℝ => s⁻¹ • (σ : 𝕄) + (p : 𝕄)) atTop (𝓝 (p : 𝕄)) := by
    have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (σ : 𝕄) |>.add_const (p : 𝕄)
    rwa [zero_smul, zero_add] at this
  have h2 := (continuousAt_rayNormalize (HS.pole 2) (raySphere_ne_zero p)).tendsto.comp h1
  rw [rayNormalize_raySphere] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have e : s⁻¹ • (σ : 𝕄) + (p : 𝕄) = s⁻¹ • ((σ : 𝕄) + s • (p : 𝕄)) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [Function.comp_apply, e, rayNormalize_smul_of_pos _ (add_ne_zero hp hσ hs.le) (inv_pos.2 hs), ray]

/-- The rays that meet a ball about `w`. -/
def rayBall (w : HS 2) (r : ℝ) : Set (HS 2) := {σ | ∃ c : ℝ, 0 < c ∧ c • (σ : 𝕄) ∈ Metric.ball (w : 𝕄) r}

theorem isOpen_rayBall (w : HS 2) (r : ℝ) : IsOpen (rayBall w r) := by
  have : rayBall w r = ⋃ c ∈ Ioi (0 : ℝ), (fun σ : HS 2 => c • (σ : 𝕄)) ⁻¹' Metric.ball (w : 𝕄) r := by
    ext σ; simp [rayBall]
  rw [this]
  exact isOpen_biUnion fun c _ => Metric.isOpen_ball.preimage (continuous_subtype_val.const_smul c)

theorem mem_rayBall {w : HS 2} {r : ℝ} (hr : 0 < r) : w ∈ rayBall w r :=
  ⟨1, one_pos, by rw [one_smul]; exact Metric.mem_ball_self hr⟩

theorem exists_rayBall_subset {w : HS 2} {V : Set (HS 2)} (hV : V ∈ 𝓝 w) : ∃ r, 0 < r ∧ rayBall w r ⊆ V := by
  have h1 : rayNormalize (HS.pole 2) ⁻¹' V ∈ 𝓝 (w : 𝕄) :=
    (continuousAt_rayNormalize _ (raySphere_ne_zero w)).preimage_mem_nhds (by rwa [rayNormalize_raySphere])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨r, hr, fun σ ⟨c, hc, h⟩ => ?_⟩
  have := hball h
  rwa [mem_preimage, rayNormalize_smul_of_pos _ (raySphere_ne_zero σ) hc, rayNormalize_raySphere] at this

/-- `ray p σ s ∈ rayBall w r` in vectors. -/
theorem ray_mem_rayBall {w : HS 2} {r s c : ℝ} (h0 : (σ : 𝕄) + s • (p : 𝕄) ≠ 0) (hc : 0 < c)
    (h : c • ((σ : 𝕄) + s • (p : 𝕄)) ∈ Metric.ball (w : 𝕄) r) : ray p σ s ∈ rayBall w r := by
  have hn := norm_pos_iff.2 h0
  refine ⟨c * ‖(σ : 𝕄) + s • (p : 𝕄)‖, mul_pos hc hn, ?_⟩
  rwa [ray, coe_rayNormalize _ h0, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]

/-- The neighbourhoods `rayBall p r` of `p` are star-shaped towards `p`. -/
theorem ray_mem_rayBall_self (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) {r : ℝ} (hr : 0 < r)
    (h : σ ∈ rayBall p r) {s : ℝ} (hs : 0 ≤ s) : ray p σ s ∈ rayBall p r := by
  obtain ⟨c, hc, h⟩ := h
  have h1 : 0 < 1 + c * s := by positivity
  refine ray_mem_rayBall (add_ne_zero hp hσ hs) (div_pos hc h1) ?_
  have := (convex_ball (p : 𝕄) r) h (Metric.mem_ball_self hr) (a := 1 / (1 + c * s)) (b := c * s / (1 + c * s))
    (by positivity) (by positivity) (by field_simp)
  convert this using 1
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> ring

/-- `rayBall w r` contains with two points of a ray the points between them. -/
theorem ray_mem_rayBall_between (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (hypPiece b)) {w : HS 2} {r : ℝ}
    (h : σ ∈ rayBall w r) {s t : ℝ} (hs : ray p σ s ∈ rayBall w r) (ht : 0 ≤ t) (hts : t ≤ s) :
    ray p σ t ∈ rayBall w r := by
  rcases ht.eq_or_lt with rfl | ht0
  · rwa [ray_zero]
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := hs
  have h0 := add_ne_zero hp hσ (ht.trans hts)
  have hn := inv_pos.2 (norm_pos_iff.2 h0)
  rw [ray, coe_rayNormalize _ h0, smul_smul] at h'
  set d := c' * ‖(σ : 𝕄) + s • (p : 𝕄)‖⁻¹ with hd
  have hd0 : 0 < d := mul_pos hc' hn
  have h1 : 0 < d * (s - t) + t * c := add_pos_of_nonneg_of_pos (mul_nonneg hd0.le (by linarith)) (mul_pos ht0 hc)
  have h2 : 0 < s := ht0.trans_le hts
  refine ray_mem_rayBall (add_ne_zero hp hσ ht) (c := d * c * s / (d * (s - t) + t * c)) (by positivity) ?_
  have := (convex_ball (w : 𝕄) r) h h' (a := d * (s - t) / (d * (s - t) + t * c))
    (b := t * c / (d * (s - t) + t * c)) (div_nonneg (mul_nonneg hd0.le (by linarith)) h1.le) (by positivity)
    (by field_simp)
  convert this using 1
  match_scalars <;> field_simp
  ring

/-- Two points `p`, `σ` of `∂ℍ²_b` with `B(p, σ) = 0` are equal. -/
theorem eq_of_null (hp : p ∈ HS.piece 2 (bdPiece b)) (hσ : σ ∈ HS.piece 2 (bdPiece b))
    (h : Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) = 0) : σ = p := by
  by_contra hne
  have hq := minkQ_bd hσ
  have h1 : tpMk p (σ : 𝕄) = 0 := by
    by_contra h2
    exact absurd (minkQ_pos_of_minkB_eq_zero (minkQ_bd hp) h h2) (by rw [hq]; exact lt_irrefl _)
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h1
  have h2 : (σ : 𝕄).1 = c * (p : 𝕄).1 := by rw [hc]; rfl
  have hc0 : 0 < c := by
    cases b
    · have h3 : (p : 𝕄).1 < 0 := hp.2
      have h4 : (σ : 𝕄).1 < 0 := hσ.2
      by_contra hc0; push Not at hc0; nlinarith
    · have h3 : 0 < (p : 𝕄).1 := hp.2
      have h4 : 0 < (σ : 𝕄).1 := hσ.2
      by_contra hc0; push Not at hc0; nlinarith
  apply hne
  rw [← rayNormalize_raySphere (HS.pole 2) σ, hc, rayNormalize_smul_of_pos _ (raySphere_ne_zero p) hc0,
    rayNormalize_raySphere]

end Ray

/-! ## 2. HS-maps: gluing and continuation -/

section Maps

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S S' : Set (HS 2)} {j k : HS 2 → M}
  {e : OpenPartialHomeomorph M (HS 2)}

/-- `σ ↦ e.symm (G • σ)` is an HS-map. -/
theorem isHSMap_symm_smul (he : e ∈ A.atlas) (G : Causal.Flat.lorentz 2) (hS : ∀ σ ∈ S, G • σ ∈ e.target) :
    IsHSMap A S fun σ => e.symm (G • σ) := by
  have hc : Continuous fun σ : HS 2 => G • σ := continuous_const_smul G
  have hcat : ∀ σ ∈ S, ContinuousAt (fun σ => e.symm (G • σ)) σ := fun σ hσ =>
    ContinuousAt.comp (g := e.symm) (f := fun σ : HS 2 => G • σ) (e.continuousAt_symm (hS σ hσ)) hc.continuousAt
  refine ⟨fun σ hσ => (hcat σ hσ).continuousWithinAt, fun σ hσ => ⟨fun hs => ?_, fun e' he' hσe' => ?_⟩⟩
  · have h1 : e.symm (G • σ) ∈ support A.atlas := mem_support.2 ⟨e, he, e.map_target (hS σ hσ)⟩
    rw [A.support_eq] at h1
    exact h1 hs
  · obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') (e.map_target (hS σ hσ)) hσe'
    refine ⟨g * G, nhdsWithin_le_nhds ?_⟩
    filter_upwards [(hcat σ hσ).eventually hg,
      hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (hS σ hσ))] with σ' h1 h2
    rw [h1, e.right_inv h2, mul_smul]

theorem isHSMap_symm (he : e ∈ A.atlas) (hS : S ⊆ e.target) : IsHSMap A S e.symm := by
  have := isHSMap_symm_smul (S := S) he 1 fun σ hσ => by rw [one_smul]; exact hS hσ
  simpa only [one_smul] using this

/-- Being an HS-map on a set is local. -/
theorem isHSMap_of_local (h : ∀ σ ∈ S, ∃ T f, IsOpen T ∧ σ ∈ T ∧ IsHSMap A T f ∧ EqOn j f T) : IsHSMap A S j := by
  refine ⟨fun σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨T, f, hT, hσT, hf, hjf⟩ := h σ hσ
    exact ((hf.continuousAt hT hσT).congr (hjf.symm.eventuallyEq_of_mem (hT.mem_nhds hσT))).continuousWithinAt
  · obtain ⟨T, f, hT, hσT, hf, hjf⟩ := h σ hσ
    rw [hjf hσT]
    refine ⟨(hf.2 σ hσT).1, fun e he hσe => ?_⟩
    obtain ⟨G, hG⟩ := hf.reading hT hσT he hσe
    refine ⟨G, nhdsWithin_le_nhds ?_⟩
    filter_upwards [hG, hT.mem_nhds hσT] with τ h1 h2
    rw [hjf h2, h1]

theorem isHSMap_congr (hj : IsHSMap A S j) (hS : IsOpen S) (h : EqOn k j S) : IsHSMap A S k :=
  isHSMap_of_local fun _ hσ => ⟨S, j, hS, hσ, hj, h⟩

/-- An HS-map composed with an element of `SO₀(1,2)`, on the preimage. -/
theorem isHSMap_comp_smul (hj : IsHSMap A S j) (hS : IsOpen S) (g : Causal.Flat.lorentz 2) :
    IsHSMap A {σ | g • σ ∈ S} fun σ => j (g • σ) := by
  have hc : Continuous fun σ : HS 2 => g • σ := continuous_const_smul g
  refine ⟨hj.1.comp hc.continuousOn fun σ hσ => hσ, fun σ hσ => ⟨(hj.2 _ hσ).1, fun e he hσe => ?_⟩⟩
  obtain ⟨G, hG⟩ := hj.reading hS hσ he hσe
  refine ⟨G * g, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hc.continuousAt.eventually hG] with σ' h1
  rw [h1, mul_smul]

/-- **Continuation along a connected set**: two HS-maps on open sets that agree near one point of a connected set `P` contained in both
agree near every point of `P`. -/
theorem eventuallyEq_of_isPreconnected [T2Space M] (hj : IsHSMap A S j) (hk : IsHSMap A S' k) (hS : IsOpen S)
    (hS' : IsOpen S') {P : Set (HS 2)} (hP : IsPreconnected P) (hPS : P ⊆ S) (hPS' : P ⊆ S') {σ τ : HS 2} (hσ : σ ∈ P)
    (hτ : τ ∈ P) (h : j =ᶠ[𝓝 σ] k) : j =ᶠ[𝓝 τ] k := by
  have ho : IsOpen (S ∩ S') := hS.inter hS'
  have hσS : σ ∈ S ∩ S' := ⟨hPS hσ, hPS' hσ⟩
  have hsub := connectedComponentIn_subset (S ∩ S') σ
  have hco : IsOpen (connectedComponentIn (S ∩ S') σ) := ho.connectedComponentIn
  have := (hj.mono (hsub.trans inter_subset_left)).eqOn (hk.mono (hsub.trans inter_subset_right)) hco
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hσS) h
  exact this.eventuallyEq_of_mem (hco.mem_nhds
    (hP.subset_connectedComponentIn hσ (subset_inter hPS hPS') hτ))

/-- **Two points with the same image** differ by an element `g` with `j ∘ g = j` near one of them. -/
theorem exists_smul_of_eq (hj : IsHSMap A S j) (hS : IsOpen S) {P₁ P₂ : HS 2} (h₁ : P₁ ∈ S) (h₂ : P₂ ∈ S)
    (hP : j P₁ = j P₂) : ∃ g : Causal.Flat.lorentz 2, g • P₁ = P₂ ∧ (fun σ => j (g • σ)) =ᶠ[𝓝 P₁] j := by
  obtain ⟨e, he, h1⟩ := A.exists_chart (hj.2 P₁ h₁).1
  obtain ⟨G₁, hG₁⟩ := hj.reading hS h₁ he h1
  obtain ⟨G₂, hG₂⟩ := hj.reading hS h₂ he (hP ▸ h1)
  have hgP : (G₂⁻¹ * G₁) • P₁ = P₂ := by
    rw [mul_smul, ← hG₁.self_of_nhds, hP, hG₂.self_of_nhds, inv_smul_smul]
  refine ⟨G₂⁻¹ * G₁, hgP, ?_⟩
  have hgt : Tendsto (fun σ => (G₂⁻¹ * G₁) • σ) (𝓝 P₁) (𝓝 P₂) := by
    have := (continuous_const_smul (G₂⁻¹ * G₁) : Continuous fun σ : HS 2 => (G₂⁻¹ * G₁) • σ).tendsto P₁
    rwa [hgP] at this
  filter_upwards [hG₁, hgt.eventually hG₂, (hj.continuousAt hS h₁).preimage_mem_nhds (e.open_source.mem_nhds h1),
    hgt.eventually ((hj.continuousAt hS h₂).preimage_mem_nhds (e.open_source.mem_nhds (hP ▸ h1)))] with σ h2 h3 h4 h5
  refine e.injOn h5 h4 ?_
  rw [h3, h2, mul_smul, smul_inv_smul]

/-- The values of an HS-map on an open subset of `ℍ²_b` are in `ℍ²_b(Σ)`. -/
theorem mem_hypPart {b : Bool} (hj : IsHSMap A S j) (hS : IsOpen S) (hSb : S ⊆ HS.piece 2 (hypPiece b)) {σ : HS 2}
    (hσ : σ ∈ S) : j σ ∈ A.hypPart b := by
  obtain ⟨e, he, hσe⟩ := A.exists_chart (hj.2 σ hσ).1
  obtain ⟨G, hG⟩ := hj.reading hS hσ he hσe
  exact Or.inl ⟨e, he, hσe, by rw [hG.self_of_nhds, HS.smul_mem_piece_iff]; exact hSb hσ⟩

end Maps

/-! ## 3. The largest continuation of `e.symm` along the rays to `p` -/

section Maximal

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {b : Bool} {p : HS 2} {r : ℝ}
  {e : OpenPartialHomeomorph M (HS 2)} {S S' : Set (HS 2)} {j k k' : HS 2 → M}

/-- **`k` continues `e.symm` on `S`**: `S ⊆ ℍ²_b` is open and star-shaped towards `p` and `k` is an HS-map on `S`, equal to
`e.symm` on `S ∩ rayBall p r`. -/
structure Continues (A : SingularHSStructure M) (b : Bool) (p : HS 2) (r : ℝ) (e : OpenPartialHomeomorph M (HS 2))
    (S : Set (HS 2)) (k : HS 2 → M) : Prop where
  isOpen : IsOpen S
  subset : S ⊆ HS.piece 2 (hypPiece b)
  star : ∀ σ ∈ S, ∀ s, 0 ≤ s → ray p σ s ∈ S
  hs : IsHSMap A S k
  eq : EqOn k e.symm (S ∩ rayBall p r)

/-- A ray enters every neighbourhood of `p`. -/
theorem exists_ray_mem (hp : p ∈ HS.piece 2 (bdPiece b)) {σ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece b)) {V : Set (HS 2)}
    (hV : V ∈ 𝓝 p) : ∃ s, 0 ≤ s ∧ ray p σ s ∈ V :=
  ((eventually_ge_atTop 0).and ((tendsto_ray hp hσ).eventually hV)).exists

theorem isPreconnected_ray (hp : p ∈ HS.piece 2 (bdPiece b)) {σ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece b)) (s : ℝ) :
    IsPreconnected (ray p σ '' Icc 0 s) :=
  isPreconnected_Icc.image _ ((continuousOn_ray hp hσ).mono Icc_subset_Ici_self)

/-- **Two continuations agree** where both are defined. -/
theorem Continues.unique [T2Space M] (hp : p ∈ HS.piece 2 (bdPiece b)) (hr : 0 < r) (h : Continues A b p r e S k)
    (h' : Continues A b p r e S' k') {σ : HS 2} (hσ : σ ∈ S) (hσ' : σ ∈ S') : k =ᶠ[𝓝 σ] k' := by
  have hσb := h.subset hσ
  obtain ⟨s, hs, hsV⟩ := exists_ray_mem hp hσb ((isOpen_rayBall p r).mem_nhds (mem_rayBall hr))
  refine eventuallyEq_of_isPreconnected h.hs h'.hs h.isOpen h'.isOpen (isPreconnected_ray hp hσb s) ?_ ?_
    ⟨s, ⟨hs, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, hs⟩, ray_zero p σ⟩ ?_
  · rintro _ ⟨t, ht, rfl⟩; exact h.star σ hσ t ht.1
  · rintro _ ⟨t, ht, rfl⟩; exact h'.star σ hσ' t ht.1
  · filter_upwards [h.isOpen.mem_nhds (h.star σ hσ s hs), h'.isOpen.mem_nhds (h'.star σ hσ' s hs),
      (isOpen_rayBall p r).mem_nhds hsV] with τ h1 h2 h3
    rw [h.eq ⟨h1, h3⟩, h'.eq ⟨h2, h3⟩]

/-- The first continuation: `e.symm` itself. -/
theorem continues_symm (hp : p ∈ HS.piece 2 (bdPiece b)) (hr : 0 < r) (he : e ∈ A.atlas) (ht : rayBall p r ⊆ e.target) :
    Continues A b p r e (rayBall p r ∩ HS.piece 2 (hypPiece b)) e.symm :=
  ⟨(isOpen_rayBall p r).inter (isOpen_hyp b), inter_subset_right,
    fun _ hσ _ hs => ⟨ray_mem_rayBall_self hp hσ.2 hr hσ.1 hs, ray_mem hp hσ.2 hs⟩,
    isHSMap_symm he (inter_subset_left.trans ht), fun _ _ => rfl⟩

/-- **There is a largest continuation.** -/
theorem exists_maximal [T2Space M] (hp : p ∈ HS.piece 2 (bdPiece b)) (hr : 0 < r) :
    ∃ R j, Continues A b p r e R j ∧ EqOn j e.symm (rayBall p r) ∧ ∀ S k, Continues A b p r e S k → S ⊆ R := by
  classical
  set R : Set (HS 2) := {σ | ∃ S k, Continues A b p r e S k ∧ σ ∈ S} with hR
  set j : HS 2 → M := fun σ => if h : ∃ S k, Continues A b p r e S k ∧ σ ∈ S then h.choose_spec.choose σ else e.symm σ
    with hj
  have key : ∀ S k, Continues A b p r e S k → EqOn j k S := fun S k h σ hσ => by
    have h1 : ∃ S k, Continues A b p r e S k ∧ σ ∈ S := ⟨S, k, h, hσ⟩
    rw [hj]; simp only [dif_pos h1]
    exact (h1.choose_spec.choose_spec.1.unique hp hr h h1.choose_spec.choose_spec.2 hσ).eq_of_nhds
  have hball : EqOn j e.symm (rayBall p r) := fun σ hσ => by
    by_cases h1 : ∃ S k, Continues A b p r e S k ∧ σ ∈ S
    · obtain ⟨S, k, h, hσS⟩ := h1
      rw [key S k h hσS]; exact h.eq ⟨hσS, hσ⟩
    · rw [hj]; simp only [dif_neg h1]
  refine ⟨R, j, ⟨?_, ?_, ?_, ?_, fun σ hσ => hball hσ.2⟩, hball, fun S k h σ hσ => ⟨S, k, h, hσ⟩⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro σ ⟨S, k, h, hσ⟩
    exact mem_of_superset (h.isOpen.mem_nhds hσ) fun τ hτ => ⟨S, k, h, hτ⟩
  · rintro σ ⟨S, k, h, hσ⟩; exact h.subset hσ
  · rintro σ ⟨S, k, h, hσ⟩ s hs; exact ⟨S, k, h, h.star σ hσ s hs⟩
  · refine isHSMap_of_local ?_
    rintro σ ⟨S, k, h, hσ⟩
    exact ⟨S, k, h.isOpen, hσ, h.hs, key S k h⟩

/-- **The values of a continuation are in `H`**, if those near `p` are. -/
theorem Continues.mapsTo {H : Set M} (hH : H ∈ A.hypRegions b) (hp : p ∈ HS.piece 2 (bdPiece b))
    (h : Continues A b p r e S k) (hn : ∀ᶠ σ in 𝓝 p, σ ∈ S → k σ ∈ H) : MapsTo k S H := by
  intro σ hσ
  obtain ⟨s, hs, hsV⟩ := exists_ray_mem hp (h.subset hσ) hn
  have h1 : k (ray p σ s) ∈ H := hsV (h.star σ hσ s hs)
  obtain ⟨x, hx, rfl⟩ := hH
  rw [connectedComponentIn_eq h1]
  have hsub : ray p σ '' Icc 0 s ⊆ S := by rintro _ ⟨t, ht, rfl⟩; exact h.star σ hσ t ht.1
  refine ((isPreconnected_ray hp (h.subset hσ) s).image k (h.hs.1.mono hsub)).subset_connectedComponentIn
    ⟨_, ⟨s, ⟨hs, le_rfl⟩, rfl⟩, rfl⟩ ?_ ⟨σ, ⟨0, ⟨le_rfl, hs⟩, ray_zero p σ⟩, rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact mem_hypPart h.hs h.isOpen h.subset (hsub hτ)

/-- **If a point of `ℍ²_b` is missing there is one of least gauge**: with `X` it, `B_c ⊆ R`, `c` the gauge of `X`. The set of the points of gauge at
most `C` outside of a neighbourhood of `p` is compact. -/
theorem exists_first (hp : p ∈ HS.piece 2 (bdPiece b)) (hr : 0 < r) {R : Set (HS 2)} (hR : IsOpen R)
    (hball : rayBall p r ∩ HS.piece 2 (hypPiece b) ⊆ R) {X₀ : HS 2} (hX₀ : X₀ ∈ HS.piece 2 (hypPiece b)) (hX₀R : X₀ ∉ R) :
    ∃ X ∈ HS.piece 2 (hypPiece b), X ∉ R ∧ horoball b p (gaugeSq p (X : 𝕄)) ⊆ R := by
  set C := gaugeSq p (X₀ : 𝕄) with hC
  set T : Set (HS 2) := ((closure (HS.piece 2 (hypPiece b)) ∩
    {σ | Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) ^ 2 ≤ C * -Causal.Flat.minkQ (σ : 𝕄)}) ∩ (rayBall p r)ᶜ) ∩ Rᶜ with hT
  have hiff : ∀ σ ∈ HS.piece 2 (hypPiece b), Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) ^ 2 ≤ C * -Causal.Flat.minkQ (σ : 𝕄) ↔
      gaugeSq p (σ : 𝕄) ≤ C := fun σ hσ => by
    rw [gaugeSq, div_le_iff₀ (neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hσ))]
  have hTc : IsCompact T := by
    refine IsClosed.isCompact (((isClosed_closure.inter (isClosed_le ?_ ?_)).inter
      (isOpen_rayBall p r).isClosed_compl).inter hR.isClosed_compl)
    · simp only [Causal.Flat.minkB]; fun_prop
    · exact continuous_const.mul (Causal.Flat.continuous_minkQ.comp continuous_subtype_val).neg
  have hTb : T ⊆ HS.piece 2 (hypPiece b) := by
    rintro σ ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
    rw [closure_hyp] at h1
    refine h1.resolve_right fun h4 => h3 ?_
    have h5 : Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) ^ 2 ≤ 0 := by
      have : Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) ^ 2 ≤ C * -Causal.Flat.minkQ (σ : 𝕄) := h2
      rwa [minkQ_bd h4, neg_zero, mul_zero] at this
    rw [eq_of_null hp h4 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _)))]
    exact mem_rayBall hr
  have hmem : ∀ σ ∈ HS.piece 2 (hypPiece b), σ ∉ R → gaugeSq p (σ : 𝕄) ≤ C → σ ∈ T := fun σ hσ hσR h =>
    ⟨⟨⟨subset_closure hσ, (hiff σ hσ).2 h⟩, fun h' => hσR (hball ⟨h', hσ⟩)⟩, hσR⟩
  obtain ⟨X, hX, hmin⟩ := hTc.exists_isMinOn ⟨X₀, hmem X₀ hX₀ hX₀R le_rfl⟩ ((continuousOn_gaugeSq b p).mono hTb)
  refine ⟨X, hTb hX, hX.2, fun σ hσ => by_contra fun hσR => ?_⟩
  have h1 : gaugeSq p (X : 𝕄) ≤ C := (hiff X (hTb hX)).1 hX.1.1.2
  exact absurd (hmin (hmem σ hσ.1 hσR (hσ.2.le.trans h1))) (not_le.2 hσ.2)

/-- **At a regular limit the continuation is not the largest one.** `X ∈ ℍ²_b`, `B_c ⊆ R` for the gauge `c` of `X`, and near `X` in `B_c` the map `j` is
`e'.symm (G • ·)`: there is a continuation defined at `X`. -/
theorem Continues.extend [T2Space M] (hp : p ∈ HS.piece 2 (bdPiece b)) (h : Continues A b p r e S j)
    (hball : rayBall p r ∩ HS.piece 2 (hypPiece b) ⊆ S) {X : HS 2} (hX : X ∈ HS.piece 2 (hypPiece b))
    (hXS : horoball b p (gaugeSq p (X : 𝕄)) ⊆ S) {e' : OpenPartialHomeomorph M (HS 2)} (he' : e' ∈ A.atlas)
    {G : Causal.Flat.lorentz 2} (hGX : G • X ∈ e'.target)
    (hG : ∀ᶠ σ in 𝓝[horoball b p (gaugeSq p (X : 𝕄))] X, j σ = e'.symm (G • σ)) :
    ∃ S' k, Continues A b p r e S' k ∧ X ∈ S' := by
  classical
  set B := horoball b p (gaugeSq p (X : 𝕄)) with hB
  set k₀ : HS 2 → M := fun σ => e'.symm (G • σ) with hk₀
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hG
  have hV' : V ∩ HS.piece 2 (hypPiece b) ∩ (fun σ => G • σ) ⁻¹' e'.target ∈ 𝓝 X :=
    inter_mem (inter_mem hV ((isOpen_hyp b).mem_nhds hX))
      ((continuous_const_smul G).continuousAt.preimage_mem_nhds (e'.open_target.mem_nhds hGX))
  obtain ⟨ρ, hρ, hW⟩ := exists_rayBall_subset hV'
  set W := rayBall X ρ with hWdef
  have hWo : IsOpen W := isOpen_rayBall X ρ
  have hBo : IsOpen B := HypComplete.isOpen_horoball b p _
  have hWb : ∀ σ ∈ W, σ ∈ HS.piece 2 (hypPiece b) := fun σ hσ => (hW hσ).1.2
  have hk₀s : IsHSMap A W k₀ := isHSMap_symm_smul he' G fun σ hσ => (hW hσ).2
  have hjk : ∀ σ ∈ B ∩ W, j =ᶠ[𝓝 σ] k₀ := fun σ hσ => by
    filter_upwards [hBo.mem_nhds hσ.1, hWo.mem_nhds hσ.2] with τ h1 h2
    exact hVV ⟨(hW h2).1.1, h1⟩
  set O : Set (HS 2) := {σ | σ ∈ W ∧ ∃ s, 0 ≤ s ∧ ray p σ s ∈ B ∩ W} with hO
  have hOo : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro σ ⟨h1, s, hs, h2⟩
    have hc : ContinuousAt (fun τ => ray p τ s) σ :=
      ContinuousAt.comp (g := fun z : HS 2 × ℝ => ray p z.1 z.2) (f := fun τ : HS 2 => (τ, s))
        (continuousAt_ray (add_ne_zero hp (hWb σ h1) hs)) (by fun_prop)
    filter_upwards [hWo.mem_nhds h1, hc.preimage_mem_nhds ((hBo.inter hWo).mem_nhds h2)] with τ h3 h4
    exact ⟨h3, s, hs, h4⟩
  have hXO : X ∈ O := by
    refine ⟨mem_rayBall hρ, ?_⟩
    have h1 : Tendsto (ray p X) (𝓝[>] 0) (𝓝 X) := by
      have := (continuousOn_ray hp hX) 0 (mem_Ici.2 le_rfl)
      rw [ContinuousWithinAt, ray_zero] at this
      exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    obtain ⟨s, h2, h3⟩ := ((h1.eventually (hWo.mem_nhds (mem_rayBall hρ))).and self_mem_nhdsWithin).exists
    exact ⟨s, (mem_Ioi.1 h3).le, ⟨ray_mem hp hX (mem_Ioi.1 h3).le, gaugeSq_ray_lt hp hX h3⟩, h2⟩
  -- on `S ∩ O` the two maps agree, by continuation along a ray
  have hagree : ∀ σ ∈ S ∩ O, j =ᶠ[𝓝 σ] k₀ := by
    rintro σ ⟨h1, h2, s, hs, h3⟩
    refine eventuallyEq_of_isPreconnected h.hs hk₀s h.isOpen hWo (isPreconnected_ray hp (hWb σ h2) s) ?_ ?_
      ⟨s, ⟨hs, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, hs⟩, ray_zero p σ⟩ (hjk _ h3)
    · rintro _ ⟨t, ht, rfl⟩; exact h.star σ h1 t ht.1
    · rintro _ ⟨t, ht, rfl⟩; exact ray_mem_rayBall_between hp (hWb σ h2) h2 h3.2 ht.1 ht.2
  set k : HS 2 → M := fun σ => if σ ∈ S then j σ else k₀ σ with hk
  have hkS : EqOn k j S := fun σ hσ => if_pos hσ
  have hkO : EqOn k k₀ O := fun σ hσ => by
    by_cases hS : σ ∈ S
    · rw [hkS hS]; exact (hagree σ ⟨hS, hσ⟩).eq_of_nhds
    · exact if_neg hS
  refine ⟨S ∪ O, k, ⟨h.isOpen.union hOo, union_subset h.subset fun σ hσ => hWb σ hσ.1, ?_, ?_, ?_⟩, Or.inr hXO⟩
  · rintro σ (hσ | ⟨h1, s, hs, h2⟩) t ht
    · exact Or.inl (h.star σ hσ t ht)
    · rcases le_total t s with hts | hts
      · refine Or.inr ⟨ray_mem_rayBall_between hp (hWb σ h1) h1 h2.2 ht hts, ?_⟩
        obtain ⟨u, hu, e1⟩ := ray_ray hp (hWb σ h1) ht hts
        exact ⟨u, hu, by rw [e1]; exact h2⟩
      · obtain ⟨u, hu, e1⟩ := ray_ray hp (hWb σ h1) hs hts
        exact Or.inl (by rw [← e1]; exact h.star _ (hXS h2.1) u hu)
  · refine isHSMap_of_local ?_
    rintro σ (hσ | hσ)
    · exact ⟨S, j, h.isOpen, hσ, h.hs, hkS⟩
    · exact ⟨O, k₀, hOo, hσ, hk₀s.mono fun τ hτ => hτ.1, hkO⟩
  · rintro σ ⟨h1, h2⟩
    have hσS : σ ∈ S := hball ⟨h2, by
      rcases h1 with h1 | h1
      · exact h.subset h1
      · exact hWb σ h1.1⟩
    rw [hkS hσS]; exact h.eq ⟨hσS, h2⟩

end Maximal

/-! ## 4. The photon `z` and the first cone point -/

section Photon

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {b : Bool} {H : Set M} {z : M}
  {e : OpenPartialHomeomorph M (HS 2)}

/-- A regular photon in the closure of a hyperbolic region of sign `b` is read in `∂ℍ²_b`. -/
theorem apply_mem_bd (hH : H ∈ A.hypRegions b) (hz : z ∈ closure H) (hzp : z ∈ A.photonPart) (hzs : z ∉ A.sing)
    (he : e ∈ A.atlas) (hze : z ∈ e.source) : e z ∈ HS.piece 2 (bdPiece b) := by
  have h1 : e z ∈ closure (HS.piece 2 (hypPiece b)) := by
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨y, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := mem_closure_iff_nhds.1 hz _ (inter_mem (inter_mem
      ((e.continuousAt hze).preimage_mem_nhds hV) (e.open_source.mem_nhds hze)) (A.isOpen_compl_sing.mem_nhds hzs))
    refine ⟨e y, h2, ?_⟩
    rcases PhotonSides.hypRegions_subset hH h5 with h6 | h6
    · rw [HS.mem_piece_iff_region]; exact (A.mem_regPiece_iff_region he h3).1 h6
    · exact absurd (A.singPiece_subset_sing _ h6) h4
  rw [closure_hyp] at h1
  refine h1.resolve_left fun h2 => ?_
  have h3 := (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hzs).1 hzp e he hze
  have h4 := HS.region_eq_of_mem h2
  rcases h3 with h3 | h3 <;> rw [HS.region_eq_of_mem h3] at h4 <;> cases b <;> exact absurd h4 (by decide)

/-- Near `e z` the points of `ℍ²_b` are sent by `e.symm` to `H`. -/
theorem eventually_symm_mem (hH : H ∈ A.hypRegions b) (hz : z ∈ closure H) (he : e ∈ A.atlas) (hzs : z ∉ A.sing)
    (hze : z ∈ e.source) : ∀ᶠ σ in 𝓝 (e z), σ ∈ HS.piece 2 (hypPiece b) → e.symm σ ∈ H := by
  obtain ⟨W, hWo, hzW, hWt, hWc⟩ := HypExpDisc.exists_nhds_isPreconnected b (e.open_target.mem_nhds (e.map_source hze))
  obtain ⟨y, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := mem_closure_iff_nhds.1 hz _ (inter_mem (inter_mem
    ((e.continuousAt hze).preimage_mem_nhds (hWo.mem_nhds hzW)) (e.open_source.mem_nhds hze))
    (A.isOpen_compl_sing.mem_nhds hzs))
  have h6 : e y ∈ HS.piece 2 (hypPiece b) := by
    rcases PhotonSides.hypRegions_subset hH h5 with h6 | h6
    · rw [HS.mem_piece_iff_region]; exact (A.mem_regPiece_iff_region he h3).1 h6
    · exact absurd (A.singPiece_subset_sing _ h6) h4
  have hs : IsHSMap A (W ∩ HS.piece 2 (hypPiece b)) e.symm := isHSMap_symm he (inter_subset_left.trans hWt)
  filter_upwards [hWo.mem_nhds hzW] with σ h7 h8
  obtain ⟨x, hx, rfl⟩ := hH
  rw [connectedComponentIn_eq h5]
  refine (hWc.image _ hs.1).subset_connectedComponentIn ⟨e y, ⟨h2, h6⟩, e.left_inv h3⟩ ?_ ⟨σ, ⟨h7, h8⟩, rfl⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact mem_hypPart hs (hWo.inter (isOpen_hyp b)) inter_subset_right hτ

/-- **The dichotomy**: `e.symm` is continued to all of `ℍ²_b`, or to an open set that contains the horodisc `B_c` of a point `X ∈ ℍ²_b` of gauge `c`,
where the limit is a singular point of `H`. -/
theorem exists_continuation (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hz : z ∈ closure H) (hzp : z ∈ A.photonPart) (hzs : z ∉ A.sing) (he : e ∈ A.atlas) (hze : z ∈ e.source) :
    ∃ r, 0 < r ∧ rayBall (e z) r ⊆ e.target ∧ ∃ S j, Continues A b (e z) r e S j ∧ EqOn j e.symm (rayBall (e z) r) ∧
      MapsTo j S (H \ A.sing) ∧ (S = HS.piece 2 (hypPiece b) ∨ ∃ X ∈ HS.piece 2 (hypPiece b),
        horoball b (e z) (gaugeSq (e z) (X : 𝕄)) ⊆ S ∧ ∃ x ∈ H ∩ A.sing,
          Tendsto j (𝓝[horoball b (e z) (gaugeSq (e z) (X : 𝕄))] X) (𝓝 x)) := by
  haveI := hA.1.t2Space
  have hp := apply_mem_bd hH hz hzp hzs he hze
  obtain ⟨r, hr, hrt⟩ := exists_rayBall_subset (e.open_target.mem_nhds (e.map_source hze))
  obtain ⟨S, j, h, hball, hmax⟩ := exists_maximal (A := A) (e := e) hp hr
  have hbS := hmax _ _ (continues_symm hp hr he hrt)
  have hjH : MapsTo j S H := h.mapsTo hH hp (by
    filter_upwards [eventually_symm_mem hH hz he hzs hze, (isOpen_rayBall _ r).mem_nhds (mem_rayBall hr)] with σ h1 h2 h3
    rw [hball h2]; exact h1 (h.subset h3))
  refine ⟨r, hr, hrt, S, j, h, hball, fun σ hσ => ⟨hjH hσ, (h.hs.2 σ hσ).1⟩, ?_⟩
  by_cases hS : S = HS.piece 2 (hypPiece b)
  · exact Or.inl hS
  right
  obtain ⟨X₀, hX₀, hX₀S⟩ : ∃ X₀ ∈ HS.piece 2 (hypPiece b), X₀ ∉ S := by
    by_contra hcon; push Not at hcon; exact hS (Subset.antisymm h.subset hcon)
  obtain ⟨X, hX, hXS, hBS⟩ := exists_first hp hr h.isOpen hbS hX₀ hX₀S
  obtain ⟨y, hy, hlim, hread⟩ := HypComplete.exists_limit_horoball hA hH hcpt (minkQ_bd hp) (h.hs.mono hBS)
    (hjH.mono_left hBS) hX rfl
  refine ⟨X, hX, hBS, y, ⟨hy, by_contra fun hys => hXS ?_⟩, hlim⟩
  obtain ⟨e', he', hye'⟩ := A.exists_chart hys
  obtain ⟨G, hG, hGX⟩ := hread e' he' hye'
  obtain ⟨S', k, hk, hXS'⟩ := h.extend hp hbS hX hBS he' (G := G) (by rw [← hGX]; exact e'.map_source hye') (by
    filter_upwards [hG, hlim.eventually (e'.open_source.mem_nhds hye')] with σ h1 h2
    rw [← h1, e'.left_inv h2])
  exact hmax S' k hk hXS'

end Photon

/-! ## 5. `j` is injective on the geodesic from `X` to `p` -/

section Geodesic

variable {b : Bool} {p X : HS 2}

/-- **The gauge of `g • P` on the segment**: if `g ∈ SO₀(1,2)` carries the point `P₂` of the geodesic from `X` to `p` to a point `P₁` nearer to `p`, it carries
the segment from `P₂` back to `X`, `X` included, into the open horodisc `B_c`, `c` the gauge of `X`. -/
theorem gaugeSq_smul_ray_lt (hp : p ∈ HS.piece 2 (bdPiece b)) (hX : X ∈ HS.piece 2 (hypPiece b))
    {g : Causal.Flat.lorentz 2} {s₁ s₂ s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ s₂) (h12 : s₂ < s₁)
    (hg : g • ray p X s₂ = ray p X s₁) : gaugeSq p (g • ray p X s : HS 2) < gaugeSq p (X : 𝕄) := by
  set L := ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) with hL
  set v : ℝ → 𝕄 := fun t => (X : 𝕄) + t • (p : 𝕄) with hv
  have hv0 : ∀ t, 0 ≤ t → v t ≠ 0 := fun t ht => add_ne_zero hp hX ht
  have hLv : ∀ t, 0 ≤ t → L (v t) ≠ 0 := fun t ht => (LinearEquiv.map_ne_zero_iff L).2 (hv0 t ht)
  have hray : ∀ t, 0 ≤ t → g • ray p X t = rayNormalize (HS.pole 2) (L (v t)) := fun t ht =>
    smul_rayNormalize g (hv0 t ht) _
  set u := -Causal.Flat.minkB (p : 𝕄) (X : 𝕄) with hu
  set q := -Causal.Flat.minkQ (X : 𝕄) with hq
  have hu0 : 0 < u := neg_pos.2 (minkB_neg hp hX)
  have hq0 : 0 < q := neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hX)
  set a := -Causal.Flat.minkB (p : 𝕄) (L (X : 𝕄)) with ha
  set m := -Causal.Flat.minkB (p : 𝕄) (L (p : 𝕄)) with hm
  have hB : ∀ t, Causal.Flat.minkB (p : 𝕄) (L (v t)) = -(a + t * m) := fun t => by
    simp only [hv, map_add, map_smul]
    rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, ha, hm]; ring
  have hQ : ∀ t, Causal.Flat.minkQ (L (v t)) = -(q + 2 * t * u) := fun t => by
    rw [hL, Causal.Flat.lorentz.minkQ_apply g.2, hv, minkQ_add_smul hp, hu, hq]; ring
  have hpos : ∀ t, 0 ≤ t → 0 < a + t * m := fun t ht => by
    have h1 := minkB_neg hp ((HS.smul_mem_piece_iff g).2 (ray_mem hp hX ht))
    rw [hray t ht, coe_rayNormalize _ (hLv t ht), Causal.Flat.minkB_smul_right, hB] at h1
    have h3 := inv_pos.2 (norm_pos_iff.2 (hLv t ht))
    by_contra hc
    push Not at hc
    nlinarith
  have hm0 : 0 ≤ m := by
    by_contra hc
    push Not at hc
    have h1 := hpos 0 le_rfl
    rw [zero_mul, add_zero] at h1
    have h3 := hpos (a / -m) (div_nonneg h1.le (by linarith))
    have h4 : a / -m * m = -a := by rw [div_neg, neg_mul, div_mul_cancel₀ _ hc.ne]
    rw [h4] at h3
    linarith
  obtain ⟨l, hl, hlv⟩ : ∃ l : ℝ, 0 < l ∧ L (v s₂) = l • v s₁ := by
    have h1 : 0 ≤ s₂ := h0.trans h2
    have h3 : 0 ≤ s₁ := h1.trans h12.le
    have h4 := congrArg (fun σ : HS 2 => (σ : 𝕄)) ((hray s₂ h1).symm.trans hg)
    simp only [ray] at h4
    rw [coe_rayNormalize _ (hLv s₂ h1), coe_rayNormalize _ (hv0 s₁ h3)] at h4
    have h5 := norm_pos_iff.2 (hLv s₂ h1)
    refine ⟨‖L (v s₂)‖ * ‖v s₁‖⁻¹, mul_pos h5 (inv_pos.2 (norm_pos_iff.2 (hv0 s₁ h3))), ?_⟩
    rw [mul_smul, ← h4, smul_smul, mul_inv_cancel₀ h5.ne', one_smul]
  have e1 : a + s₂ * m = l * u := by
    have h1 := hB s₂
    rw [hlv, Causal.Flat.minkB_smul_right, hv, minkB_add_smul hp] at h1
    rw [hu]; linarith
  have e2 : q + 2 * s₂ * u = l ^ 2 * (q + 2 * s₁ * u) := by
    have h1 := hQ s₂
    rw [hlv, Causal.Flat.minkQ_smul, hv, minkQ_add_smul hp] at h1
    rw [hu, hq]; rw [hu, hq] at h1; linarith
  have hsu : 0 ≤ s * u := mul_nonneg h0 hu0.le
  have hl1 : l ^ 2 < 1 := by
    by_contra hc
    push Not at hc
    have h1 : 0 ≤ s₂ * u := mul_nonneg (h0.trans h2) hu0.le
    have h3 : s₂ * u < s₁ * u := mul_lt_mul_of_pos_right h12 hu0
    nlinarith
  have h5 : a + s * m ≤ l * u := by rw [← e1]; nlinarith
  have h6 : (a + s * m) ^ 2 < u ^ 2 := by
    have := pow_le_pow_left₀ (hpos s h0).le h5 2
    nlinarith [mul_lt_mul_of_pos_right hl1 (pow_pos hu0 2)]
  rw [hray s h0, coe_rayNormalize _ (hLv s h0),
    gaugeSq_smul _ (inv_ne_zero (norm_ne_zero_iff.2 (hLv s h0))), gaugeSq, gaugeSq, hB, hQ,
    show Causal.Flat.minkB (p : 𝕄) (X : 𝕄) = -u by rw [hu, neg_neg], neg_neg, neg_sq, neg_sq, ← hq,
    div_lt_div_iff₀ (by linarith) hq0]
  nlinarith [mul_lt_mul_of_pos_right h6 hq0, mul_nonneg (sq_nonneg u) hsu]

/-- **`j` is injective on the geodesic from `X` to `p`** (N65 § 2, step 1): `j` an HS-map on the horodisc `B_c`, `c` the gauge of `X`, whose limit at `X` is a
singular point. -/
theorem eq_of_ray_eq {M : Type*} [TopologicalSpace M] [T2Space M] {A : SingularHSStructure M} {j : HS 2 → M} {x : M}
    (hp : p ∈ HS.piece 2 (bdPiece b)) (hX : X ∈ HS.piece 2 (hypPiece b))
    (hj : IsHSMap A (horoball b p (gaugeSq p (X : 𝕄))) j) (hx : x ∈ A.sing)
    (hlim : Tendsto j (𝓝[horoball b p (gaugeSq p (X : 𝕄))] X) (𝓝 x)) {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h2 : 0 < s₂)
    (h : j (ray p X s₁) = j (ray p X s₂)) : s₁ = s₂ := by
  -- it is enough to exclude `s₂ < s₁`
  suffices key : ∀ {s₁ s₂ : ℝ}, 0 < s₂ → s₂ < s₁ → j (ray p X s₁) = j (ray p X s₂) → False by
    rcases lt_trichotomy s₁ s₂ with h3 | h3 | h3
    · exact (key h1 h3 h.symm).elim
    · exact h3
    · exact (key h2 h3 h).elim
  intro s₁ s₂ h2 h12 h
  set B := horoball b p (gaugeSq p (X : 𝕄)) with hB
  have hBo : IsOpen B := HypComplete.isOpen_horoball b p _
  have hrB : ∀ s, 0 < s → ray p X s ∈ B := fun s hs => ⟨ray_mem hp hX hs.le, gaugeSq_ray_lt hp hX hs⟩
  obtain ⟨g, hg, hgj⟩ := exists_smul_of_eq hj hBo (hrB s₂ h2) (hrB s₁ (h2.trans h12)) h.symm
  have hgB : ∀ s, 0 ≤ s → s ≤ s₂ → g • ray p X s ∈ B := fun s h0 hs =>
    ⟨(HS.smul_mem_piece_iff g).2 (ray_mem hp hX h0), gaugeSq_smul_ray_lt hp hX h0 hs h12 hg⟩
  have hgc : Continuous fun σ : HS 2 => g • σ := continuous_const_smul g
  have heq : ∀ s ∈ Ioc 0 s₂, j (g • ray p X s) = j (ray p X s) := fun s hs => by
    have hP : IsPreconnected (ray p X '' Ioc 0 s₂) := isPreconnected_Ioc.image _
      ((continuousOn_ray hp hX).mono fun t ht => ht.1.le)
    refine (eventuallyEq_of_isPreconnected (isHSMap_comp_smul hj hBo g) hj (hBo.preimage hgc) hBo hP ?_ ?_
      ⟨s₂, ⟨h2, le_rfl⟩, rfl⟩ ⟨s, hs, rfl⟩ hgj).eq_of_nhds
    · rintro _ ⟨t, ht, rfl⟩; exact hgB t ht.1.le ht.2
    · rintro _ ⟨t, ht, rfl⟩; exact hrB t ht.1
  have hX0 : g • X ∈ B := by have := hgB 0 le_rfl h2.le; rwa [ray_zero] at this
  have ht : Tendsto (ray p X) (𝓝[>] 0) (𝓝 X) := by
    have := (continuousOn_ray hp hX) 0 (mem_Ici.2 le_rfl)
    rw [ContinuousWithinAt, ray_zero] at this
    exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have l1 : Tendsto (fun s => j (ray p X s)) (𝓝[>] 0) (𝓝 x) :=
    hlim.comp (tendsto_nhdsWithin_iff.2 ⟨ht, by filter_upwards [self_mem_nhdsWithin] with s hs using hrB s hs⟩)
  have l2 : Tendsto (fun s => j (g • ray p X s)) (𝓝[>] 0) (𝓝 (j (g • X))) :=
    (hj.continuousAt hBo hX0).tendsto.comp ((hgc.tendsto X).comp ht)
  have l3 : j (g • X) = x := tendsto_nhds_unique (l2.congr' (by
    filter_upwards [Ioc_mem_nhdsGT h2] with s hs using heq s hs)) l1
  exact (hj.2 _ hX0).1 (l3 ▸ hx)

end Geodesic

/-! ## 6. The geodesic and the horodisc in polar coordinates about `X` -/

section Polar

variable {b : Bool} {p X : HS 2}

/-- **The direction of `p` at `X`**: `p = k (X̂ + w)`, `k > 0`, `w` a direction. -/
theorem exists_dir (hp : p ∈ HS.piece 2 (bdPiece b)) (hX : X ∈ HS.piece 2 (hypPiece b)) (F : TFrame X) :
    ∃ φ₀ k : ℝ, 0 < k ∧ (p : 𝕄) = k • (hatVec F + dirVec F φ₀) := by
  have hκ : 0 < |F.κ|⁻¹ := inv_pos.2 (abs_pos.2 F.hκ)
  set k := -Causal.Flat.minkB (p : 𝕄) (hatVec F) with hk
  have hk0 : 0 < k := by
    rw [hk, hatVec, Causal.Flat.minkB_smul_right]
    have := minkB_neg hp hX
    nlinarith
  set w := k⁻¹ • (p : 𝕄) + (-1 : ℝ) • hatVec F with hw
  have e1 : Causal.Flat.minkB (hatVec F) (hatVec F) = -1 := by
    rw [← Causal.Flat.minkQ_eq_minkB, ConeRecut.minkQ_hatVec]
  have h1 : Causal.Flat.minkB w (hatVec F) = 0 := by
    rw [hw, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left, e1,
      show Causal.Flat.minkB (p : 𝕄) (hatVec F) = -k by rw [hk, neg_neg]]
    field_simp; ring
  have h2 : Causal.Flat.minkQ w = 1 := by
    rw [hw, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, minkQ_bd hp, ConeRecut.minkQ_hatVec,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
      show Causal.Flat.minkB (p : 𝕄) (hatVec F) = -k by rw [hk, neg_neg]]
    field_simp; ring
  obtain ⟨φ₀, h3⟩ := ConeRecut.exists_dirVec_eq F h1 h2
  refine ⟨φ₀, k, hk0, ?_⟩
  rw [← h3, hw, smul_add, smul_add, smul_smul, mul_inv_cancel₀ hk0.ne', smul_smul]
  module

variable {F : TFrame X} {φ₀ k : ℝ}

/-- `p` is the point of height `π/4` in its direction. -/
theorem pol_quarter (hk : 0 < k) (hpk : (p : 𝕄) = k • (hatVec F + dirVec F φ₀)) : pol F (Real.pi / 4, φ₀) = p := by
  have h2 : (0 : ℝ) < √2 / 2 := by positivity
  have e : polVec F (Real.pi / 4) φ₀ = (√2 / 2 * k⁻¹) • (p : 𝕄) := by
    rw [polVec, Real.cos_pi_div_four, Real.sin_pi_div_four, hpk, smul_smul, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one,
      smul_add]
  rw [pol, e, rayNormalize_smul_of_pos _ (raySphere_ne_zero p) (mul_pos h2 (inv_pos.2 hk)), rayNormalize_raySphere]

/-- The points of height in `]0, π/4[` in the direction of `p` are those of the geodesic from `X` to `p`. -/
theorem pol_eq_ray (hp : p ∈ HS.piece 2 (bdPiece b)) (hX : X ∈ HS.piece 2 (hypPiece b)) (hk : 0 < k)
    (hpk : (p : 𝕄) = k • (hatVec F + dirVec F φ₀)) {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi / 4)) :
    ∃ s, 0 < s ∧ pol F (t, φ₀) = ray p X s := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ⟨ht.1, by linarith [ht.2]⟩
  have hcs : 0 < Real.cos t - Real.sin t := by
    rw [← Real.sin_pi_div_two_sub]
    exact sub_pos.2 (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.2]))
  have hκ : 0 < |F.κ| := abs_pos.2 F.hκ
  have hs0 : 0 < |F.κ| * Real.sin t / (k * (Real.cos t - Real.sin t)) := by positivity
  refine ⟨_, hs0, ?_⟩
  have hXv : (X : 𝕄) = |F.κ| • hatVec F := by rw [hatVec, smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  have e : polVec F t φ₀ = ((Real.cos t - Real.sin t) * |F.κ|⁻¹) •
      ((X : 𝕄) + (|F.κ| * Real.sin t / (k * (Real.cos t - Real.sin t))) • (p : 𝕄)) := by
    rw [polVec, hXv, hpk]
    match_scalars <;> (field_simp; try ring)
  rw [pol, e, rayNormalize_smul_of_pos _ (add_ne_zero hp hX hs0.le) (mul_pos hcs (inv_pos.2 hκ)), ray]

/-- **Near `X`, the directions close to the one of `p` enter the horodisc `B_c`**, `c` the gauge of `X`: with `d = B(w₀, w)`, `B_c` is
`sin t (1 + d²) < 2 d cos t`. -/
theorem exists_rect (hX : X ∈ HS.piece 2 (hypPiece b)) (hk : 0 < k)
    (hpk : (p : 𝕄) = k • (hatVec F + dirVec F φ₀)) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ t ∈ Ioo 0 ρ, ∀ φ, |φ - φ₀| < ρ →
      pol F (t, φ) ∈ horoball b p (gaugeSq p (X : 𝕄)) := by
  set d : ℝ → ℝ := fun φ => Causal.Flat.minkB (dirVec F φ₀) (dirVec F φ) with hd
  have hdc : Continuous d := by
    have h1 : Continuous fun φ : ℝ => (Circle.exp φ : ℂ) := continuous_subtype_val.comp Circle.exp.continuous
    simp only [hd, F.minkB_eq, ConeRecut.ta_dirVec, ConeRecut.cz_dirVec]
    exact continuous_const.add ((continuous_const.mul (Complex.continuous_re.comp h1)).add
      (continuous_const.mul (Complex.continuous_im.comp h1)))
  have hd1 : d φ₀ = 1 := by
    simp only [hd]; rw [← Causal.Flat.minkQ_eq_minkB, ConeRecut.minkQ_dirVec]
  have hBh : Causal.Flat.minkB (hatVec F) (hatVec F) = -1 := by
    rw [← Causal.Flat.minkQ_eq_minkB, ConeRecut.minkQ_hatVec]
  have hBw : ∀ φ, Causal.Flat.minkB (hatVec F) (dirVec F φ) = 0 := fun φ => by
    rw [Causal.Flat.minkB_comm]; exact ConeRecut.minkB_dirVec_hatVec F φ
  have hB : ∀ t φ, Causal.Flat.minkB (p : 𝕄) (polVec F t φ) = -(k * (Real.cos t - Real.sin t * d φ)) := fun t φ => by
    rw [hpk, polVec, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right,
      Causal.Flat.minkB_add_right]
    simp only [Causal.Flat.minkB_smul_right]
    rw [hBh, hBw, ConeRecut.minkB_dirVec_hatVec, show Causal.Flat.minkB (dirVec F φ₀) (dirVec F φ) = d φ from rfl]; ring
  have hgX : gaugeSq p (X : 𝕄) = k ^ 2 := by
    have hκ : |F.κ|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.2 F.hκ)
    rw [← gaugeSq_smul p hκ (X : 𝕄)]
    show gaugeSq p (hatVec F) = _
    have h1 : Causal.Flat.minkB (p : 𝕄) (hatVec F) = -k := by
      rw [hpk, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left, hBh, ConeRecut.minkB_dirVec_hatVec]; ring
    rw [gaugeSq, h1, ConeRecut.minkQ_hatVec, neg_neg, div_one, neg_sq]
  have hcont : Continuous fun v : ℝ × ℝ => 2 * d v.2 * Real.cos v.1 - Real.sin v.1 * (1 + d v.2 ^ 2) := by
    have := hdc.comp (continuous_snd (X := ℝ) (Y := ℝ))
    simp only [Function.comp_def] at this
    fun_prop
  have hev : ∀ᶠ v : ℝ × ℝ in 𝓝 (0, φ₀), 0 < 2 * d v.2 * Real.cos v.1 - Real.sin v.1 * (1 + d v.2 ^ 2) :=
    continuousAt_const.eventually_lt hcont.continuousAt (by simp [hd1])
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hπ := Real.pi_pos
  refine ⟨min ρ (Real.pi / 4), lt_min hρ (by positivity), fun t ht φ hφ => ?_⟩
  have ht4 : t < Real.pi / 4 := ht.2.trans_le (min_le_right _ _)
  have h1 := hball (y := (t, φ)) (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ⟨ht.2.trans_le (min_le_left _ _), hφ.trans_le (min_le_left _ _)⟩)
  simp only at h1
  have hs : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ⟨ht.1, by linarith⟩
  refine ⟨(ConeRecut.pol_mem_hypPiece_iff F hX ht.1.le (by linarith) φ).2 ht4, ?_⟩
  have hv0 := ConeRecut.polVec_ne_zero F t φ
  have hcos : 0 < Real.cos (2 * t) := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith⟩
  rw [hgX, pol, coe_rayNormalize _ hv0, gaugeSq_smul _ (inv_ne_zero (norm_ne_zero_iff.2 hv0)), gaugeSq, hB,
    ConeRecut.minkQ_polVec, neg_neg, neg_sq, div_lt_iff₀ hcos, mul_pow]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos hk 2)
  have h3 := Real.sin_sq_add_cos_sq t
  rw [Real.cos_two_mul]
  nlinarith [mul_pos hs h1]

end Polar

/-! ## 7. A thin sector around the geodesic -/

section Sector

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {X : HS 2} {F : TFrame X} {θ δ : ℝ}
  {Q : ℝ × ℝ → M} {j : HS 2 → M} {B W : Set (HS 2)} {φ₀ : ℝ}

theorem exists_tube {a b : ℝ} (hab : a ≤ b) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (h : Icc a b ×ˢ {φ₀} ⊆ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ t, a ≤ t → t < b + η → ∀ φ, |φ - φ₀| < η → (t, φ) ∈ U := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hU h
  obtain ⟨η₁, hη₁, h4⟩ := Metric.isOpen_iff.1 hu b (h1 ⟨hab, le_rfl⟩)
  obtain ⟨η₂, hη₂, h5⟩ := Metric.isOpen_iff.1 hv φ₀ (h2 rfl)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun t ha hb φ hφ => h3 ⟨?_, h5 ?_⟩⟩
  · rcases le_total t b with h | h
    · exact h1 ⟨ha, h⟩
    · refine h4 ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left η₁ η₂]
  · rw [Metric.mem_ball, Real.dist_eq]; exact hφ.trans_le (min_le_right _ _)

/-- An HS-map read in polar coordinates is locally injective. -/
theorem exists_injOn_pol {S : Set (HS 2)} (hj : IsHSMap A S j) (hS : IsOpen S) {v : ℝ × ℝ}
    (hv : v.1 ∈ Ioo 0 Real.pi) (hvS : pol F v ∈ S) : ∃ U ∈ 𝓝 v, InjOn (fun w => j (pol F w)) U := by
  obtain ⟨O, hO, hi⟩ := hj.exists_injOn hS hvS
  refine ⟨(pol F ⁻¹' O) ∩ (Ioo 0 Real.pi ×ˢ Ioo (v.2 - 1) (v.2 + 1)), inter_mem
    ((ConeRecut.continuous_pol F).continuousAt.preimage_mem_nhds hO)
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hv, by linarith, by linarith⟩), ?_⟩
  rintro w ⟨h1, h2⟩ w' ⟨h3, h4⟩ h
  refine ConeRecut.injOn_pol F le_rfl (I := Ioo (v.2 - 1) (v.2 + 1)) (fun φ h5 φ' h6 => ?_) h2 h4 (hi h1 h3 h)
  rw [abs_lt]
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, Real.pi_gt_three]

/-- **The thin sector**: `j` an HS-map on `B ∪ W`, tending to the cone point `x` at `X` within `B`; `B` contains near `X` the directions close to `φ₀`, and
the points of height `< π/4` in the direction `φ₀`; the one of height `π/4` is in `W`; `j` is injective on these points. Then `j` is defined and injective on
a thin sector around them, of height `π/4 + η`. -/
theorem exists_thin [T2Space M] (hQ : ConeRecut.ConePolar A x F θ δ Q) (hB : IsOpen B) (hW : IsOpen W)
    (hj : IsHSMap A (B ∪ W) j) {ρ : ℝ} (hρ : 0 < ρ) (hrect : ∀ t ∈ Ioo 0 ρ, ∀ φ, |φ - φ₀| < ρ → pol F (t, φ) ∈ B)
    (hseg : ∀ t ∈ Ioo 0 (Real.pi / 4), pol F (t, φ₀) ∈ B) (hend : pol F (Real.pi / 4, φ₀) ∈ W)
    (hlim : Tendsto j (𝓝[B] X) (𝓝 x))
    (hinj : ∀ t ∈ Ioc 0 (Real.pi / 4), ∀ t' ∈ Ioc 0 (Real.pi / 4), j (pol F (t, φ₀)) = j (pol F (t', φ₀)) → t = t')
    {ε : ℝ} (hε : 0 < ε) : ∃ η, 0 < η ∧ η < ε ∧
      (∀ v ∈ Ioo 0 (Real.pi / 4 + η) ×ˢ Ioo (φ₀ - η) (φ₀ + η), pol F v ∈ B ∪ W) ∧
      InjOn (fun v => j (pol F v)) (Ioo 0 (Real.pi / 4 + η) ×ˢ Ioo (φ₀ - η) (φ₀ + η)) := by
  have hπ := Real.pi_pos
  have hS : IsOpen (B ∪ W) := hB.union hW
  have hpc := ConeRecut.continuous_pol F
  set f : ℝ × ℝ → M := fun v => j (pol F v) with hf
  -- the radial part
  set τ := min (min ρ δ) (Real.pi / 4) with hτ
  have hτ0 : 0 < τ := lt_min (lt_min hρ hQ.δ_pos) (by positivity)
  have hτρ : τ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hτδ : τ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hτπ : τ ≤ Real.pi / 4 := min_le_right _ _
  set α := min ρ (θ / 2) with hα
  have hα0 : 0 < α := lt_min hρ (half_pos hQ.θ_pos)
  have hαρ : α ≤ ρ := min_le_left _ _
  have hαθ : α ≤ θ / 2 := min_le_right _ _
  set W₁ : Set (ℝ × ℝ) := Ioo 0 τ ×ˢ Ioo (φ₀ - α) (φ₀ + α) with hW₁
  have hW₁B : ∀ v ∈ W₁, pol F v ∈ B := fun v hv => hrect v.1 ⟨hv.1.1, hv.1.2.trans_le hτρ⟩ v.2 (by
    rw [abs_lt]; constructor <;> linarith [hv.2.1, hv.2.2])
  have hW₁δ : ∀ v ∈ W₁, v.1 ∈ Ioo 0 δ := fun v hv => ⟨hv.1.1, hv.1.2.trans_le hτδ⟩
  have hw : ∀ s ∈ Ico (0 : ℝ) 1, ((1 - s) * (τ / 2), φ₀) ∈ W₁ := fun s hs =>
    ⟨⟨mul_pos (by linarith [hs.2]) (half_pos hτ0), by nlinarith [hs.1, hs.2]⟩, by linarith, by linarith⟩
  have hw0 : Tendsto (fun s : ℝ => (1 - s) * (τ / 2)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => (1 - s) * (τ / 2)) (𝓝 1) (𝓝 ((1 - 1) * (τ / 2))) := Continuous.tendsto (by fun_prop) 1
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨c, hc⟩ := hQ.radial (J := f) (W := W₁) (isPreconnected_Ioo.prod isPreconnected_Ioo) hW₁δ
    (fun v hv => ConeRecut.reads_of_isHSMap hj hS (Or.inl (hW₁B v hv))) (w := fun s => ((1 - s) * (τ / 2), φ₀))
    (by fun_prop) hw hw0 (by
      refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h2 : Tendsto (fun t : ℝ => pol F (t, φ₀)) (𝓝 0) (𝓝 (pol F (0, φ₀))) :=
          (hpc.comp (continuous_id.prodMk continuous_const)).tendsto 0
        rw [ConeRecut.pol_zero] at h2
        exact h2.comp hw0
      · filter_upwards [Ico_mem_nhdsLT one_pos] with s hs using hW₁B _ (hw s hs))
  have hc' : ∀ v ∈ W₁, f v = Q (v.1, v.2 + c) := fun v hv => (hc v hv).self_of_nhds
  have hi₁ : InjOn f W₁ := hQ.injOn hW₁δ hc' fun v hv v' hv' => by
    rw [abs_lt]; constructor <;> linarith [hv.2.1, hv.2.2, hv'.2.1, hv'.2.2]
  -- the compact segments
  have hsegS : ∀ t ∈ Ioc 0 (Real.pi / 4), pol F (t, φ₀) ∈ B ∪ W := fun t ht => by
    rcases ht.2.lt_or_eq with h | h
    · exact Or.inl (hseg t ⟨ht.1, h⟩)
    · rw [h]; exact Or.inr hend
  have hfc : ∀ v, pol F v ∈ B ∪ W → ContinuousAt f v := fun v hv =>
    ContinuousAt.comp (g := j) (hj.continuousAt hS hv) hpc.continuousAt
  have hK : ∀ {a : ℝ}, 0 < a → IsCompact (Icc a (Real.pi / 4) ×ˢ ({φ₀} : Set ℝ)) := fun _ =>
    isCompact_Icc.prod isCompact_singleton
  have hKm : ∀ {a : ℝ}, 0 < a → ∀ v ∈ Icc a (Real.pi / 4) ×ˢ ({φ₀} : Set ℝ),
      v = (v.1, φ₀) ∧ v.1 ∈ Ioc 0 (Real.pi / 4) := fun ha v hv =>
    ⟨Prod.ext rfl hv.2, ha.trans_le hv.1.1, hv.1.2⟩
  -- away from `X` the values are away from `x`
  have hK₂ := hK (half_pos hτ0)
  obtain ⟨N', N, hN'o, hNo, hN', hxN, hNN⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK₂.image_of_continuousOn (f := f) fun v hv => by
      obtain ⟨h1, h2⟩ := hKm (half_pos hτ0) v hv
      exact (hfc v (by rw [h1]; exact hsegS _ h2)).continuousWithinAt) (isCompact_singleton (x := x)) (by
    rw [Set.disjoint_singleton_right]
    rintro ⟨v, hv, h⟩
    obtain ⟨h1, h2⟩ := hKm (half_pos hτ0) v hv
    exact (hj.2 _ (hsegS _ h2)).1 (by
      have h3 : j (pol F (v.1, φ₀)) = x := by rw [← h1]; exact h
      rw [h3]; exact hQ.mem_sing))
  obtain ⟨ε₁, hε₁, hN⟩ := hQ.exists_forall_mem hc' (fun v hv => hv.1.1) (hNo.mem_nhds (hxN rfl))
  set a := min ε₁ (τ / 2) / 2 with ha
  have ha0 : 0 < a := half_pos (lt_min hε₁ (half_pos hτ0))
  have ha1 : a < ε₁ := by linarith [min_le_left ε₁ (τ / 2), lt_min hε₁ (half_pos hτ0)]
  have ha2 : a < τ / 2 := by linarith [min_le_right ε₁ (τ / 2), lt_min hε₁ (half_pos hτ0)]
  -- injectivity near the compact segment from height `a`
  obtain ⟨U₁, hU₁o, hKU₁, hi₂⟩ := Set.InjOn.exists_isOpen_superset (f := f) (s := Icc a (Real.pi / 4) ×ˢ ({φ₀} : Set ℝ))
    (fun v hv v' hv' h => by
      obtain ⟨h1, h2⟩ := hKm ha0 v hv
      obtain ⟨h3, h4⟩ := hKm ha0 v' hv'
      rw [h1, h3] at h
      rw [h1, h3, hinj _ h2 _ h4 h]) (hK ha0)
    (fun v hv => by
      obtain ⟨h1, h2⟩ := hKm ha0 v hv
      exact hfc v (by rw [h1]; exact hsegS _ h2))
    (fun v hv => by
      obtain ⟨h1, h2⟩ := hKm ha0 v hv
      exact exists_injOn_pol hj hS ⟨h2.1, by linarith [h2.2]⟩ (by rw [h1]; exact hsegS _ h2))
  have hKS : ∀ {a : ℝ}, 0 < a → ∀ v ∈ Icc a (Real.pi / 4) ×ˢ ({φ₀} : Set ℝ), pol F v ∈ B ∪ W := fun ha v hv => by
    obtain ⟨h1, h2⟩ := hKm ha v hv
    rw [h1]; exact hsegS _ h2
  have hU₀o : IsOpen (pol F ⁻¹' (B ∪ W)) := hS.preimage hpc
  obtain ⟨η₁, hη₁, hT₁⟩ := exists_tube (by linarith) (hU₁o.inter hU₀o) (φ₀ := φ₀) (a := a) (b := Real.pi / 4)
    fun v hv => ⟨hKU₁ hv, hKS ha0 v hv⟩
  have hU₂o : IsOpen (pol F ⁻¹' (B ∪ W) ∩ f ⁻¹' N') :=
    (show ContinuousOn f (pol F ⁻¹' (B ∪ W)) from fun v hv => (hfc v hv).continuousWithinAt).isOpen_inter_preimage
      hU₀o hN'o
  obtain ⟨η₂, hη₂, hT₂⟩ := exists_tube (by linarith) hU₂o (φ₀ := φ₀) (a := τ / 2) (b := Real.pi / 4)
    fun v hv => ⟨hKS (half_pos hτ0) v hv, hN' ⟨v, hv, rfl⟩⟩
  set η := min (min η₁ η₂) (min α (ε / 2)) with hη
  have l1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : η ≤ α := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη0 : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hα0 (half_pos hε))
  have habs : ∀ v ∈ Ioo 0 (Real.pi / 4 + η) ×ˢ Ioo (φ₀ - η) (φ₀ + η), |v.2 - φ₀| < η := fun v hv => by
    rw [abs_lt]; constructor <;> linarith [hv.2.1, hv.2.2]
  have m1 : ∀ v ∈ Ioo 0 (Real.pi / 4 + η) ×ˢ Ioo (φ₀ - η) (φ₀ + η), v.1 < τ → v ∈ W₁ := fun v hv h =>
    ⟨⟨hv.1.1, h⟩, by linarith [hv.2.1], by linarith [hv.2.2]⟩
  have m2 : ∀ v ∈ Ioo 0 (Real.pi / 4 + η) ×ˢ Ioo (φ₀ - η) (φ₀ + η), a ≤ v.1 → v ∈ U₁ ∩ pol F ⁻¹' (B ∪ W) := fun v hv h =>
    hT₁ v.1 h (by linarith [hv.1.2]) v.2 ((habs v hv).trans_le l1)
  have m3 : ∀ v ∈ Ioo 0 (Real.pi / 4 + η) ×ˢ Ioo (φ₀ - η) (φ₀ + η), τ / 2 ≤ v.1 → f v ∈ N' := fun v hv h =>
    (hT₂ v.1 h (by linarith [hv.1.2]) v.2 ((habs v hv).trans_le l2)).2
  have key : ∀ v ∈ Ioo 0 (Real.pi / 4 + η) ×ˢ Ioo (φ₀ - η) (φ₀ + η), ∀ v' ∈ Ioo 0 (Real.pi / 4 + η) ×ˢ Ioo (φ₀ - η) (φ₀ + η),
      v.1 < a → τ ≤ v'.1 → f v ≠ f v' := fun v hv v' hv' h1 h2 h => by
    have h3 : f v ∈ N := hN v (m1 v hv (by linarith)) (h1.trans ha1)
    exact Set.disjoint_left.1 hNN (m3 v' hv' (by linarith)) (h ▸ h3)
  refine ⟨η, hη0, by linarith, fun v hv => ?_, fun v hv v' hv' h => ?_⟩
  · rcases lt_or_ge v.1 a with h | h
    · exact Or.inl (hW₁B v (m1 v hv (by linarith)))
    · exact (m2 v hv h).2
  · rcases lt_or_ge v.1 a with h1 | h1
    · rcases lt_or_ge v'.1 τ with h2 | h2
      · exact hi₁ (m1 v hv (by linarith)) (m1 v' hv' h2) h
      · exact (key v hv v' hv' h1 h2 h).elim
    · rcases lt_or_ge v'.1 a with h2 | h2
      · rcases lt_or_ge v.1 τ with h3 | h3
        · exact hi₁ (m1 v hv h3) (m1 v' hv' (by linarith)) h
        · exact (key v' hv' v hv h2 h3 h.symm).elim
      · exact hi₂ (m2 v hv h1).1 (m2 v' hv' h2).1 h

end Sector

/-! ## 8. The theorem -/

section Main

variable {b : Bool} {p X : HS 2}

/-- **The gauge** `β(σ) = |B(σ, p)| / √(−Q(σ))` of N65 § 2 (« β_p »). -/
def gauge (p σ : HS 2) : ℝ := |Causal.Flat.minkB (σ : 𝕄) (p : 𝕄)| / √(-Causal.Flat.minkQ (σ : 𝕄))

/-- **The horodisc** `B_c = {σ ∈ ℍ²_b : β(σ) < c}`. -/
def gaugeDisc (b : Bool) (p : HS 2) (c : ℝ) : Set (HS 2) := {σ | σ ∈ HS.piece 2 (hypPiece b) ∧ gauge p σ < c}

theorem gauge_nonneg (p σ : HS 2) : 0 ≤ gauge p σ := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem gauge_sq {σ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece b)) : gauge p σ ^ 2 = gaugeSq p (σ : 𝕄) := by
  rw [gauge, div_pow, sq_abs, Real.sq_sqrt (neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hσ)).le, gaugeSq,
    Causal.Flat.minkB_comm]

theorem gauge_pos (hp : p ∈ HS.piece 2 (bdPiece b)) (hX : X ∈ HS.piece 2 (hypPiece b)) : 0 < gauge p X :=
  div_pos (abs_pos.2 (by rw [Causal.Flat.minkB_comm]; exact (minkB_neg hp hX).ne))
    (Real.sqrt_pos.2 (neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hX)))

/-- `B_c` is `GX.HypComplete.horoball b p (c²)`. -/
theorem gaugeDisc_eq {c : ℝ} (hc : 0 ≤ c) : gaugeDisc b p c = horoball b p (c ^ 2) := by
  ext σ
  refine and_congr_right fun hσ => ?_
  rw [← gauge_sq hσ, sq_lt_sq₀ (gauge_nonneg p σ) hc]

/-- **The geodesic from `X` to `p`**, without its ends: the points `[X + s p]`, `s > 0`. -/
def geodesic (p X : HS 2) : Set (HS 2) := {σ | ∃ s : ℝ, 0 < s ∧ σ = ray p X s}

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H : Set M} {z x : M}
  {e : OpenPartialHomeomorph M (HS 2)} {c : ℝ} {j : HS 2 → M}

/-- **`X` is a first cone point of the horodiscs at `p`** (N65 § 2, step 1, case (b)): `j` is an HS-map on `B_c` with values in `H ∖ 𝒮`, equal to `e.symm` near `p`,
`X ∈ ℍ²_b` has `β(X) = c`, and `j → x ∈ H ∩ 𝒮` at `X` within `B_c`; with the injectivity of `j` on the geodesic from `X` to `p` and on thin sectors around it. -/
structure IsFirstCone (A : SingularHSStructure M) (H : Set M) (b : Bool) (e : OpenPartialHomeomorph M (HS 2)) (p : HS 2)
    (c : ℝ) (j : HS 2 → M) (X : HS 2) (x : M) : Prop where
  c_pos : 0 < c
  /-- `j` is an HS-map on `B_c` -/
  hs : IsHSMap A (gaugeDisc b p c) j
  /-- its values are in `H ∖ 𝒮` -/
  maps : MapsTo j (gaugeDisc b p c) (H \ A.sing)
  /-- `j = e.symm` on a neighbourhood of `p` in `HS²` -/
  near : j =ᶠ[𝓝 p] e.symm
  mem_hyp : X ∈ HS.piece 2 (hypPiece b)
  /-- `β(X) = c` -/
  gauge_eq : gauge p X = c
  /-- `x` is a singular point of `H` -/
  mem_sing : x ∈ H ∩ A.sing
  /-- `j → x` at `X` within `B_c` -/
  lim : Tendsto j (𝓝[gaugeDisc b p c] X) (𝓝 x)
  /-- `j` is injective on the geodesic from `X` to `p`, `p` included; this geodesic is in `B_c` -/
  geodesic_subset : geodesic p X ⊆ gaugeDisc b p c
  injOn_geodesic : InjOn j (insert p (geodesic p X))
  /-- for every frame at `X`, `p` is the point of height `π/4` in a direction `φ₀`; there is an open arc `I′ = ]a', b'[` around `φ₀`, as thin as one likes, and
  `t₂` with `π/4 < t₂ ≤ 3π/4`, such that every point of the sector `S(I′, t₂)` is in `B_c` or in the domain where `j` is `e.symm`, and `j` is an injective HS-map on it -/
  exists_sector : ∀ F : TFrame X, ∃ φ₀ : ℝ, pol F (Real.pi / 4, φ₀) = p ∧ ∀ ε : ℝ, 0 < ε → ∃ a' b' t₂ : ℝ,
    φ₀ ∈ Ioo a' b' ∧ b' - a' < ε ∧ Real.pi / 4 < t₂ ∧ t₂ ≤ 3 * Real.pi / 4 ∧
    sector F (Ioo a' b') t₂ ⊆ gaugeDisc b p c ∪ {σ | σ ∈ e.target ∧ j =ᶠ[𝓝 σ] e.symm} ∧
    IsHSMap A (sector F (Ioo a' b') t₂) j ∧ InjOn j (sector F (Ioo a' b') t₂)

/-- A singular point of a hyperbolic region of sign `b` has a link, and every link of it is at `p̄` over a point of `ℍ²_b`. -/
theorem exists_link (hH : H ∈ A.hypRegions b) (hx : x ∈ H ∩ A.sing) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ C.pt ∈ HS.piece 2 (hypPiece b)) ∧
      ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C → C.pt ∈ HS.piece 2 (hypPiece b) := by
  obtain ⟨L, i, C, hC, hp⟩ := (PhotonSides.hypRegions_subset hH hx.1).resolve_left
    fun h => A.regPiece_subset_compl_sing _ h hx.2
  refine ⟨⟨L, i, C, hC, hp⟩, fun L' _ C' hC' => ?_⟩
  rw [HS.mem_piece_iff_region, hC.region_eq_all hC']
  exact HS.region_eq_of_mem hp

/-- **The horodiscs at a photon grow until the first cone point** (N65 § 2, step 1). `A` a singular HS-surface on `M`, `H` a hyperbolic region of sign `b` with compact
closure, `z ∈ closure H` a photon, not singular, `e` a chart at `z`, `p = e z`. Then either (a) there is an HS-map `j` on all of `ℍ²_b`, with values in `H ∖ 𝒮`, equal
to `e.symm` near `p`; or (b) there is a first cone point. -/
theorem first_cone (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hz : z ∈ closure H) (hzp : z ∈ A.photonPart) (hzs : z ∉ A.sing) (he : e ∈ A.atlas) (hze : z ∈ e.source) :
    (∃ j : HS 2 → M, IsHSMap A (HS.piece 2 (hypPiece b)) j ∧ MapsTo j (HS.piece 2 (hypPiece b)) (H \ A.sing) ∧
      j =ᶠ[𝓝 (e z)] e.symm) ∨
    ∃ (c : ℝ) (j : HS 2 → M) (X : HS 2) (x : M), IsFirstCone A H b e (e z) c j X x := by
  haveI := hA.1.t2Space
  have hp := apply_mem_bd hH hz hzp hzs he hze
  obtain ⟨r, hr, hrt, S, j, h, hball, hjH, hS | ⟨X, hX, hBS, x, hx, hlim⟩⟩ :=
    exists_continuation hA hH hcpt hz hzp hzs he hze
  · subst hS
    exact Or.inl ⟨j, h.hs, hjH, hball.eventuallyEq_of_mem ((isOpen_rayBall _ r).mem_nhds (mem_rayBall hr))⟩
  right
  have hWo := isOpen_rayBall (e z) r
  have hpW : e z ∈ rayBall (e z) r := mem_rayBall hr
  have hBe : gaugeDisc b (e z) (gauge (e z) X) = horoball b (e z) (gaugeSq (e z) (X : 𝕄)) := by
    rw [gaugeDisc_eq (gauge_nonneg _ _), gauge_sq hX]
  have hBo := HypComplete.isOpen_horoball b (e z) (gaugeSq (e z) (X : 𝕄))
  have hjB : IsHSMap A (horoball b (e z) (gaugeSq (e z) (X : 𝕄))) j := h.hs.mono hBS
  have hjU : IsHSMap A (horoball b (e z) (gaugeSq (e z) (X : 𝕄)) ∪ rayBall (e z) r) j := isHSMap_of_local (by
    rintro σ (hσ | hσ)
    · exact ⟨_, j, hBo, hσ, hjB, fun _ _ => rfl⟩
    · exact ⟨_, e.symm, hWo, hσ, isHSMap_symm he hrt, hball⟩)
  have hrB : ∀ s, 0 < s → ray (e z) X s ∈ horoball b (e z) (gaugeSq (e z) (X : 𝕄)) := fun s hs =>
    ⟨ray_mem hp hX hs.le, gaugeSq_ray_lt hp hX hs⟩
  have hjz : j (e z) = z := by rw [hball hpW, e.left_inv hze]
  have hne : ∀ s, 0 < s → j (ray (e z) X s) ≠ z := fun s hs heq =>
    Set.disjoint_left.1 (RegionFrontier.disjoint_photonPart_of_mem_hypRegions hH) (hjH (hBS (hrB s hs))).1 (by rw [heq]; exact hzp)
  have hinj : ∀ {s₁ s₂ : ℝ}, 0 < s₁ → 0 < s₂ → j (ray (e z) X s₁) = j (ray (e z) X s₂) → s₁ = s₂ := fun h1 h2 h3 =>
    eq_of_ray_eq hp hX hjB hx.2 hlim h1 h2 h3
  refine ⟨gauge (e z) X, j, X, x, gauge_pos hp hX, hBe ▸ hjB, hBe ▸ hjH.mono_left hBS,
    hball.eventuallyEq_of_mem (hWo.mem_nhds hpW), hX, rfl, hx, by rw [hBe]; exact hlim, ?_, ?_, fun F => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; rw [hBe]; exact hrB s hs
  · rintro _ (rfl | ⟨s, hs, rfl⟩) _ (rfl | ⟨t, ht, rfl⟩) heq
    · rfl
    · exact absurd (heq.symm.trans hjz) (hne t ht)
    · exact absurd (heq.trans hjz) (hne s hs)
    · rw [hinj hs ht heq]
  obtain ⟨φ₀, k, hk, hpk⟩ := exists_dir hp hX F
  have hq := pol_quarter hk hpk
  refine ⟨φ₀, hq, fun ε hε => ?_⟩
  have hπ := Real.pi_pos
  obtain ⟨⟨L, _, C, hC, hCp⟩, -⟩ := exists_link hH hx
  obtain ⟨δ, Q, hQ⟩ := ConeRecut.exists_conePolar hC hCp hX F
  obtain ⟨ρ, hρ, hrect⟩ := exists_rect (b := b) hX hk hpk
  have hpt : ∀ t ∈ Ioc 0 (Real.pi / 4), t = Real.pi / 4 ∧ pol F (t, φ₀) = e z ∨
      ∃ s, 0 < s ∧ pol F (t, φ₀) = ray (e z) X s := fun t ht => by
    rcases ht.2.lt_or_eq with h1 | h1
    · exact Or.inr (pol_eq_ray hp hX hk hpk ⟨ht.1, h1⟩)
    · exact Or.inl ⟨h1, by rw [h1, hq]⟩
  obtain ⟨η, hη, hηε, hsub, hi⟩ := exists_thin hQ hBo hWo hjU hρ hrect (fun t ht => by
      obtain ⟨s, hs, h1⟩ := pol_eq_ray hp hX hk hpk ht
      rw [h1]; exact hrB s hs) (by rw [hq]; exact hpW) hlim (fun t ht t' ht' heq => by
      have key : pol F (t, φ₀) = pol F (t', φ₀) := by
        rcases hpt t ht with ⟨-, h1⟩ | ⟨s, hs, h1⟩ <;> rcases hpt t' ht' with ⟨-, h2⟩ | ⟨s', hs', h2⟩
        · rw [h1, h2]
        · rw [h1, h2] at heq; exact absurd (heq.symm.trans hjz) (hne s' hs')
        · rw [h1, h2] at heq; exact absurd (heq.trans hjz) (hne s hs)
        · rw [h1, h2] at heq ⊢; rw [hinj hs hs' heq]
      rw [← ConeRecut.hgt_pol F ⟨ht.1.le, by linarith [ht.2]⟩ φ₀, key,
        ConeRecut.hgt_pol F ⟨ht'.1.le, by linarith [ht'.2]⟩ φ₀])
    (ε := min (ε / 2) (Real.pi / 2)) (lt_min (half_pos hε) (by positivity))
  have h1 := hηε.trans_le (min_le_left _ _)
  have h2 := hηε.trans_le (min_le_right _ _)
  have hsub' : sector F (Ioo (φ₀ - η) (φ₀ + η)) (Real.pi / 4 + η) ⊆
      horoball b (e z) (gaugeSq (e z) (X : 𝕄)) ∪ rayBall (e z) r := by
    rintro _ ⟨v, hv, rfl⟩; exact hsub v hv
  refine ⟨φ₀ - η, φ₀ + η, Real.pi / 4 + η, ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith,
    fun σ hσ => ?_, hjU.mono hsub', ?_⟩
  · rcases hsub' hσ with h3 | h3
    · exact Or.inl (hBe ▸ h3)
    · exact Or.inr ⟨hrt h3, hball.eventuallyEq_of_mem (hWo.mem_nhds h3)⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ heq
    exact congrArg (pol F) (hi hv hv' heq)

/-- **Case (b) gives the hypotheses of the re-cut**: at a first cone point of cone angle `≤ 2π` the sector can be re-cut (`GX.ConeRecut.exists_isConeRecut_of_ray`), for every
frame at `X`, with an arc `I′` around the direction of `p` as thin as one likes and a height `t₁` beyond `∂ℍ²_b`. -/
theorem IsFirstCone.exists_isConeRecut (h : IsFirstCone A H b e p c j X x) (hA : IsSingularHSSurface M A)
    (hH : H ∈ A.hypRegions b) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hC : A.IsApexLink x C)
    (hθ : C.coneAngle ≤ 2 * Real.pi) (F : TFrame X) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ₀ a' a b₁ b' t₁ t₂ : ℝ, pol F (Real.pi / 4, φ₀) = p ∧ a' < a ∧ φ₀ ∈ Ioo a b₁ ∧ b₁ < b' ∧ b' - a' < ε ∧
      b' - a' < C.coneAngle ∧ Real.pi / 4 < t₁ ∧ t₁ < t₂ ∧ t₂ ≤ 3 * Real.pi / 4 ∧
      IsHSMap A (sector F (Ioo a' b') t₂) j ∧ InjOn j (sector F (Ioo a' b') t₂) ∧
      ∃ (U : TopologicalSpace.Opens M) (A' : SingularHSStructure U) (h : ℝ ≃ₜ ℝ),
        ConeRecut.IsConeRecut A x F C.coneAngle a' a b₁ b' t₁ j U A' h := by
  have hCp := (exists_link hH h.mem_sing).2 L C hC
  have hθ0 := C.coneAngle_pos_of_timelike (minkQ_lt_zero_of_mem_hypPiece hCp)
  obtain ⟨φ₀, hq, hs⟩ := h.exists_sector F
  obtain ⟨a', b', t₂, hφ, hw, ht, ht', -, hj, hi⟩ := hs (min ε C.coneAngle) (lt_min hε hθ0)
  have hπ := Real.pi_pos
  have hX := h.mem_hyp
  -- the direction of `p` enters the horodisc
  have hlim : Tendsto (fun t => j (pol F (t, φ₀))) (𝓝[>] 0) (𝓝 x) := by
    refine h.lim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h2 : Tendsto (fun t : ℝ => pol F (t, φ₀)) (𝓝 0) (𝓝 (pol F (0, φ₀))) :=
        ((ConeRecut.continuous_pol F).comp (continuous_id.prodMk continuous_const)).tendsto 0
      rw [ConeRecut.pol_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · have hp : p ∈ HS.piece 2 (bdPiece b) := by
        rw [← hq]; exact (ConeRecut.pol_mem_bdPiece_iff F hX (by positivity) (by linarith) φ₀).2 rfl
      obtain ⟨φ₁, k, hk, hpk⟩ := exists_dir hp hX F
      have h3 : dirVec F φ₀ = dirVec F φ₁ := by
        obtain ⟨-, n, hn⟩ := (ConeRecut.pol_eq_pol_iff F (v := (Real.pi / 4, φ₀)) (v' := (Real.pi / 4, φ₁))
          ⟨by positivity, by simp only; linarith⟩ ⟨by positivity, by simp only; linarith⟩).1 (hq.trans (pol_quarter hk hpk).symm)
        simp only at hn
        rw [hn, dirVec, dirVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      rw [← h3] at hpk
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with t ht3
      obtain ⟨s, hs3, h4⟩ := pol_eq_ray hp hX hk hpk ht3
      exact h.geodesic_subset ⟨s, hs3, h4⟩
  obtain ⟨U, A', H', hR⟩ := ConeRecut.exists_isConeRecut_of_ray hA hC hCp hθ hX F (a' := a') (a := (a' + φ₀) / 2)
    (b := (φ₀ + b') / 2) (b' := b') (by linarith [hφ.1]) (by linarith [hφ.1, hφ.2]) (by linarith [hφ.2])
    (hw.trans_le (min_le_right _ _)) (t₁ := (Real.pi / 4 + t₂) / 2) (t₂ := t₂) (by linarith) (by linarith)
    (by linarith) hj hi hφ hlim
  exact ⟨φ₀, a', (a' + φ₀) / 2, (φ₀ + b') / 2, b', (Real.pi / 4 + t₂) / 2, t₂, hq, by linarith [hφ.1],
    ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, by linarith [hφ.2], hw.trans_le (min_le_left _ _),
    hw.trans_le (min_le_right _ _), by linarith, by linarith, ht', hj, hi, U, A', H', hR⟩

/-- **The two cases exclude each other.** -/
theorem IsFirstCone.no_full [T2Space M] (h : IsFirstCone A H b e p c j X x) (hp : p ∈ HS.piece 2 (bdPiece b)) :
    ¬ ∃ j' : HS 2 → M, IsHSMap A (HS.piece 2 (hypPiece b)) j' ∧ j' =ᶠ[𝓝 p] e.symm := by
  rintro ⟨j', hj', hn⟩
  have hX := h.mem_hyp
  have hBe := gaugeDisc_eq (b := b) (p := p) h.c_pos.le
  have hBo : IsOpen (gaugeDisc b p c) := by rw [hBe]; exact HypComplete.isOpen_horoball b p _
  have hEq : EqOn j j' (gaugeDisc b p c) := fun σ hσ => by
    obtain ⟨s, hs, h1⟩ := exists_ray_mem hp hσ.1 (eventually_eventually_nhds.2 (h.near.trans hn.symm))
    have hsub : ray p σ '' Icc 0 s ⊆ gaugeDisc b p c := by
      rintro _ ⟨t, ht, rfl⟩; rw [hBe] at hσ ⊢; exact ray_mem_horoball hp hσ ht.1
    exact (eventuallyEq_of_isPreconnected h.hs hj' hBo (isOpen_hyp b) (isPreconnected_ray hp hσ.1 s) hsub
      (fun τ hτ => (hsub hτ).1) ⟨s, ⟨hs, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, hs⟩, ray_zero p σ⟩ h1).eq_of_nhds
  haveI : (𝓝[gaugeDisc b p c] X).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [hBe]; exact HypComplete.mem_closure_horoball (minkQ_bd hp) hX (by rw [← gauge_sq hX, h.gauge_eq]))
  have h1 : x = j' X := tendsto_nhds_unique h.lim (((hj'.continuousAt (isOpen_hyp b) hX).tendsto.mono_left
    nhdsWithin_le_nhds).congr' (hEq.symm.eventuallyEq_of_mem self_mem_nhdsWithin))
  exact (hj'.2 X hX).1 (h1 ▸ h.mem_sing.2)

end Main

/-! ## 9. Instances -/

section Instances

/-- **The instance `HS²` of `first_cone`, case (a)**, both signs `b`: `H = ℍ²_b`, `z = p` any point of `∂ℍ²_b`, `e` the identity chart, `j = id`. All the hypotheses hold, (a)
holds and (b) does not. -/
theorem instance_hs2 (b : Bool) {z : HS 2} (hz : z ∈ HS.piece 2 (bdPiece b)) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let H := HS.piece 2 (hypPiece b)
    let e := OpenPartialHomeomorph.refl (HS 2)
    IsSingularHSSurface (HS 2) A ∧ H ∈ A.hypRegions b ∧ IsCompact (closure H) ∧ z ∈ closure H ∧ z ∈ A.photonPart ∧
      z ∉ A.sing ∧ e ∈ A.atlas ∧ z ∈ e.source ∧ IsHSMap A (HS.piece 2 (hypPiece b)) id ∧
      MapsTo id (HS.piece 2 (hypPiece b)) (H \ A.sing) ∧ id =ᶠ[𝓝 (e z)] e.symm ∧
      ¬ ∃ (c : ℝ) (j : HS 2 → HS 2) (X x : HS 2), IsFirstCone A H b e (e z) c j X x := by
  intro A H e
  have hH : H ∈ A.hypRegions b := by
    rw [SingularHSStructure.hypRegions_ofHSSurface_hs2]; exact mem_singleton _
  have he : e ∈ A.atlas := SingularHSStructure.mem_atlas_ofHSSurface_hs2.2 rfl
  refine ⟨isSingularHSSurface_ofHSSurface (HS 2), hH, isClosed_closure.isCompact, by rw [closure_hyp]; exact Or.inr hz,
    AnnulusFullTurn.mem_photonPart_of_regPiece ⟨e, he, mem_univ _, hz⟩, notMem_empty z, he, mem_univ z,
    isHSMap_symm he (subset_univ _), fun σ hσ => ⟨hσ, notMem_empty σ⟩, EventuallyEq.rfl, ?_⟩
  rintro ⟨c, j, X, x, h⟩
  exact notMem_empty x h.mem_sing.2

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {X : HS 2} {F : TFrame X} {x : M} {b : Bool}

/-- If `j₁` is an HS-map on a sector at `X` that goes beyond `∂ℍ²_b` and tends to a singular point at `X`, then at the photon `z = j₁(P₁)`, `P₁` the point of `∂ℍ²_b` of a direction of the
sector, no HS-map of all of `ℍ²_b` continues `e.symm`. -/
theorem no_full_of_sector [T2Space M] (hX : X ∈ HS.piece 2 (hypPiece b)) {a' b' t₂ φ₁ : ℝ} (hφ : φ₁ ∈ Ioo a' b')
    (ht : Real.pi / 4 < t₂) (ht' : t₂ ≤ Real.pi) {j₁ : HS 2 → M} (hj₁ : IsHSMap A (sector F (Ioo a' b') t₂) j₁)
    (hlim : Tendsto j₁ (𝓝[sector F (Ioo a' b') t₂] X) (𝓝 x)) (hx : x ∈ A.sing) {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (hze : j₁ (pol F (Real.pi / 4, φ₁)) ∈ e.source) :
    ¬ ∃ j : HS 2 → M, IsHSMap A (HS.piece 2 (hypPiece b)) j ∧ j =ᶠ[𝓝 (e (j₁ (pol F (Real.pi / 4, φ₁))))] e.symm := by
  rintro ⟨j, hj, hn⟩
  have hπ := Real.pi_pos
  have hSo := ConeRecut.isOpen_sector F (I := Ioo a' b') isOpen_Ioo ht'
  have hP : pol F (Real.pi / 4, φ₁) ∈ sector F (Ioo a' b') t₂ := ⟨_, ⟨⟨by positivity, ht⟩, hφ⟩, rfl⟩
  obtain ⟨G, hG⟩ := hj₁.reading hSo hP he hze
  have hGc : Continuous fun σ : HS 2 => G • σ := continuous_const_smul G
  rw [hG.self_of_nhds] at hn
  have h1 : (fun σ => j (G • σ)) =ᶠ[𝓝 (pol F (Real.pi / 4, φ₁))] j₁ := by
    filter_upwards [hG, hGc.continuousAt.eventually hn, (hj₁.continuousAt hSo hP).preimage_mem_nhds
      (e.open_source.mem_nhds hze)] with σ h2 h3 h4
    rw [h3, ← h2, e.left_inv h4]
  -- the part of the sector in `ℍ²_b`
  set S₀ := sector F (Ioo a' b') (Real.pi / 4) with hS₀
  have hS₀o : IsOpen S₀ := ConeRecut.isOpen_sector F isOpen_Ioo (by linarith)
  have hS₀s : S₀ ⊆ sector F (Ioo a' b') t₂ := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨v, ⟨⟨hv.1.1, hv.1.2.trans ht⟩, hv.2⟩, rfl⟩
  have hS₀b : S₀ ⊆ HS.piece 2 (hypPiece b) := by
    rintro _ ⟨v, hv, rfl⟩
    exact (ConeRecut.pol_mem_hypPiece_iff F hX hv.1.1.le (by linarith [hv.1.2]) v.2).2 hv.1.2
  have hS₀c : IsPreconnected S₀ :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (ConeRecut.continuous_pol F).continuousOn
  have hcφ : Continuous fun t : ℝ => pol F (t, φ₁) := (ConeRecut.continuous_pol F).comp (continuous_id.prodMk continuous_const)
  obtain ⟨t, h2, h3⟩ := ((hcφ.continuousAt.eventually (eventually_eventually_nhds.2 h1)).filter_mono
    (nhdsWithin_le_nhds (s := Iio (Real.pi / 4))) |>.and (Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 4 by positivity))).exists
  have hEq : EqOn (fun σ => j (G • σ)) j₁ S₀ :=
    ((isHSMap_comp_smul hj (isOpen_hyp b) G).mono fun σ hσ => (HS.smul_mem_piece_iff G).2 (hS₀b hσ)).eqOn
      (hj₁.mono hS₀s) hS₀o hS₀c ⟨(t, φ₁), ⟨h3, hφ⟩, rfl⟩ h2
  haveI : (𝓝[S₀] X).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto (f := fun t : ℝ => pol F (t, φ₁)) (b := 𝓝[>] 0) ?_ ?_)
    · have := hcφ.tendsto 0
      rw [ConeRecut.pol_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with s hs using ⟨(s, φ₁), ⟨hs, hφ⟩, rfl⟩
  have hGX : G • X ∈ HS.piece 2 (hypPiece b) := (HS.smul_mem_piece_iff G).2 hX
  have h4 : j (G • X) = x := tendsto_nhds_unique
    ((((hj.continuousAt (isOpen_hyp b) hGX).tendsto.comp (hGc.tendsto X)).mono_left nhdsWithin_le_nhds).congr'
      (hEq.eventuallyEq_of_mem self_mem_nhdsWithin)) (hlim.mono_left (nhdsWithin_mono _ hS₀s))
  exact (hj.2 _ hGX).1 (h4 ▸ hx)

/-- **The instance of case (b)**: the suspension `𝔢(L)` of an elliptic circle of any cone angle `θ > 0` at a point of `ℍ²_b`, both signs `b`; `H` the hyperbolic region of `p̄`, `z` a regular photon of
`closure H`, `e` any chart at `z`. All the hypotheses of `first_cone` hold, (a) does not, and there is a first cone point. -/
theorem instance_suspension (b : Bool) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (H : Set (BiSusp L)) (z : BiSusp L),
      haveI := C.nonempty
      C.coneAngle = θ ∧ C.pt ∈ HS.piece 2 (hypPiece b) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      H ∈ Δ.suspStructure.hypRegions b ∧ IsCompact (closure H) ∧ z ∈ closure H ∧ z ∈ Δ.suspStructure.photonPart ∧
      z ∉ Δ.suspStructure.sing ∧ Δ.suspStructure.IsApexLink (BiSusp.north L) C ∧ (∃ e ∈ Δ.suspStructure.atlas, z ∈ e.source) ∧
      ∀ e ∈ Δ.suspStructure.atlas, z ∈ e.source →
        (¬ ∃ j : HS 2 → BiSusp L, IsHSMap Δ.suspStructure (HS.piece 2 (hypPiece b)) j ∧ j =ᶠ[𝓝 (e z)] e.symm) ∧
        ∃ (c : ℝ) (j : HS 2 → BiSusp L) (X : HS 2), IsFirstCone Δ.suspStructure H b e (e z) c j X (BiSusp.north L) := by
  have hq := minkQ_lt_zero_of_mem_hypPiece (HypComplete.basePt_mem b)
  obtain ⟨L, _, C, hpt, hang, -⟩ := exists_elliptic_coneAngle hq hθ
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  haveI := C.t2Space_susp
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  have hX : C.pt ∈ HS.piece 2 (hypPiece b) := hpt ▸ HypComplete.basePt_mem b
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece hX)
  obtain ⟨Q, hQ, -⟩ := ConeRecut.exists_conePolar_susp Δ F
  have hπ := Real.pi_gt_three
  set β := min θ 1 / 2 with hβ
  have hβ0 : 0 < β := half_pos (lt_min hθ one_pos)
  have hβθ : β < θ := by linarith [min_le_left θ 1, lt_min hθ one_pos]
  have hβ1 : β < 1 := by linarith [min_le_right θ 1, lt_min hθ one_pos]
  obtain ⟨j₁, hj₁, -, hlim⟩ := hQ.exists_sectorMap (a' := 0) (b' := β) (t₂ := Real.pi / 2) (by rw [hang]; linarith)
    (by linarith) (by linarith)
  have hSo := ConeRecut.isOpen_sector F (I := Ioo 0 β) isOpen_Ioo (t := Real.pi / 2) (by linarith)
  have hφ : β / 2 ∈ Ioo 0 β := ⟨by linarith, by linarith⟩
  have hP : pol F (Real.pi / 4, β / 2) ∈ sector F (Ioo 0 β) (Real.pi / 2) := ⟨_, ⟨⟨by positivity, by linarith⟩, hφ⟩, rfl⟩
  set z := j₁ (pol F (Real.pi / 4, β / 2)) with hz
  have hzs : z ∉ Δ.suspStructure.sing := (hj₁.2 _ hP).1
  have hzp : z ∈ Δ.suspStructure.photonPart := by
    obtain ⟨e, he, hze⟩ := Δ.suspStructure.exists_chart hzs
    obtain ⟨G, hG⟩ := hj₁.reading hSo hP he hze
    refine AnnulusFullTurn.mem_photonPart_of_regPiece (b := b) ⟨e, he, hze, ?_⟩
    rw [hG.self_of_nhds, HS.smul_mem_piece_iff]
    exact (ConeRecut.pol_mem_bdPiece_iff F hX (by positivity) (by linarith) _).2 rfl
  have hN : BiSusp.north L ∈ Δ.suspStructure.hypPart b :=
    Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hX⟩
  set H := connectedComponentIn (Δ.suspStructure.hypPart b) (BiSusp.north L) with hH
  have hHr : H ∈ Δ.suspStructure.hypRegions b := ⟨_, hN, rfl⟩
  -- the part of the sector in `ℍ²_b` is sent to `H`
  set S₀ := sector F (Ioo 0 β) (Real.pi / 4) with hS₀
  have hS₀o : IsOpen S₀ := ConeRecut.isOpen_sector F isOpen_Ioo (by linarith)
  have hS₀s : S₀ ⊆ sector F (Ioo 0 β) (Real.pi / 2) := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨v, ⟨⟨hv.1.1, by linarith [hv.1.2]⟩, hv.2⟩, rfl⟩
  have hS₀b : S₀ ⊆ HS.piece 2 (hypPiece b) := by
    rintro _ ⟨v, hv, rfl⟩
    exact (ConeRecut.pol_mem_hypPiece_iff F hX hv.1.1.le (by linarith [hv.1.2]) v.2).2 hv.1.2
  have hS₀c : IsPreconnected S₀ :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (ConeRecut.continuous_pol F).continuousOn
  have hcφ : Continuous fun t : ℝ => pol F (t, β / 2) := (ConeRecut.continuous_pol F).comp (continuous_id.prodMk continuous_const)
  have hNc : BiSusp.north L ∈ closure (j₁ '' S₀) := by
    refine mem_closure_of_tendsto (f := fun t : ℝ => j₁ (pol F (t, β / 2))) (b := 𝓝[>] 0) ?_ ?_
    · refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have := hcφ.tendsto 0
        rw [ConeRecut.pol_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with s hs using
          ⟨(s, β / 2), ⟨hs, hφ⟩, rfl⟩
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with s hs using
        ⟨_, ⟨(s, β / 2), ⟨hs, hφ⟩, rfl⟩, rfl⟩
  have hS₀H : j₁ '' S₀ ⊆ H := by
    have h1 : IsPreconnected (insert (BiSusp.north L) (j₁ '' S₀)) :=
      (hS₀c.image _ (hj₁.1.mono hS₀s)).subset_closure (subset_insert _ _) (insert_subset hNc subset_closure)
    refine (subset_insert _ _).trans (h1.subset_connectedComponentIn (mem_insert _ _) (insert_subset hN ?_))
    rintro _ ⟨σ, hσ, rfl⟩
    exact mem_hypPart (hj₁.mono hS₀s) hS₀o hS₀b hσ
  have hzH : z ∈ closure H := by
    refine mem_closure_of_tendsto (f := fun t : ℝ => j₁ (pol F (t, β / 2))) (b := 𝓝[<] (Real.pi / 4)) ?_ ?_
    · exact ((hj₁.continuousAt hSo hP).tendsto.comp (hcφ.tendsto (Real.pi / 4))).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 4 by positivity)] with s hs using
        hS₀H ⟨_, ⟨(s, β / 2), ⟨hs, hφ⟩, rfl⟩, rfl⟩
  have hcpt : IsCompact (closure H) := isClosed_closure.isCompact
  refine ⟨L, inferInstance, C, Δ, H, z, hang, hX, Δ.isSingularHSSurface, hHr, hcpt, hzH, hzp, hzs,
    Δ.isApexLink_north, Δ.suspStructure.exists_chart hzs, fun e he hze => ?_⟩
  have hno := no_full_of_sector hX hφ (by linarith) (by linarith) hj₁ hlim (Or.inl rfl) he hze
  obtain ⟨c, j, X, x, h⟩ := (first_cone Δ.isSingularHSSurface hHr hcpt hzH hzp hzs he hze).resolve_left
    fun ⟨j, h1, _, h3⟩ => hno ⟨j, h1, h3⟩
  have hx : x = BiSusp.north L := by
    have h1 : x ∈ BiSusp.poles L := h.mem_sing.2
    rw [BiSusp.poles_eq] at h1
    refine h1.resolve_right ?_
    rintro rfl
    -- the south pole is over `−p`
    have h2 : (-C.pt : HS 2) ∈ HS.piece 2 (hypPiece b) := (exists_link hHr h.mem_sing).2 L C.antipode Δ.isApexLink_south
    cases b
    · have h3 := (show Causal.Flat.IsFutureTimelike _ from h2).1
      have h4 := (show Causal.Flat.IsFutureTimelike _ from hX).1
      rw [coe_neg_sphere, neg_neg] at h3
      simp only [Prod.fst_neg] at h4
      linarith
    · have h3 := (show Causal.Flat.IsFutureTimelike _ from h2).1
      have h4 := (show Causal.Flat.IsFutureTimelike _ from hX).1
      rw [coe_neg_sphere] at h3
      simp only [Prod.fst_neg] at h3
      linarith
  exact ⟨hno, c, j, X, hx ▸ h⟩

end Instances

end GX.HypFirstCone
