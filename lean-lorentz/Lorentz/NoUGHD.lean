import Lorentz.NoUGHD.Dimension

/-!
# ERS, Conjecture 4.81 read literally: data on a winding hypersurface with no unique globally hyperbolic development

Programme target T-loc-quasilinear-no-ughd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1077–1082`.

> There are quasilinear wave equations of the form (4.61) for which there exists initial data such that there does not exist *any* UGHD. (`:1080`)

**The reading.** `S` is any connected embedded spacelike hypersurface, as `:814` says: not a closed subset, and nothing like achronal. In every example here `S` winds round
and is not closed. That `S` winding round destroys uniqueness is the authors' own remark, for the linear wave equation (`:930`), and their Figure 16 draws a straight `S`. So this
settles the printed sentence and **not the scenario of `:1082`**: an example
in the plane with `S = {y = 0}`, the scenario of `:1082`, is `Lorentz.Quasilinear.ers_conjecture_4_81_line` (`Lorentz.NoUGHDLine`), and with `S = {x⁰ = 0}` for every `d ≥ 1` `ers_conjecture_4_81_flat` (`Lorentz.NoUGHDFlat`). What this module has and
they have not is `F = 0`, and data that come from a solution near the closure of a bounded `S`.

* **`ers_conjecture_4_81_winding`: the printed sentence holds in this reading, on `ℝ^{d+1}` for every `d ≥ 1`.** The equation is `g^{μν}(u, du) ∂_μ ∂_ν u = 0`, `g` smooth and Lorentz metric
  valued for all `(u, du)`. `ers_conjecture_4_81_plane`: the equation and the data of the logarithmic spiral, `Lorentz.QuasilinearUniqueness.Examples`, where
  `g` depends on `u` only.
* `exists_data_no_ughd`: the same with what is known of the data. `S` is bounded, and the data are those of a solution on a neighbourhood of the closure
  of `S`; so no singularity of the data is the cause. The winding of `S` is, and `S` has an edge. **In every neighbourhood of `S` two GHDs have different values at one
  point**: « there is no neighbourhood of `S` on which the solution is uniquely defined » (`:1082`). The equation is neither subluminal nor superluminal, for
  any flat Lorentzian metric, as the paper expects (`:1077`).
* `spiral_third_development`: the third development of `:821`. For two GHDs and any common development `V` of them, a third GHD differs from both at a point of `V`.

The mechanism. As in the authors' scenario (`:1082`), the images of the bands `]-δ, 4 - δ[`, `δ → 0`, are an infinite family of GHDs that come back arbitrarily near `S`. It differs
from their Figure 16: there `S` is straight, and a domain bends round and comes back to `S` from the side it left. Here it is `S` that turns round the origin (round a codimension-two
plane if `d > 1`): a development goes from one turn of `S` to the next, a third of a turn of angle, and arrives from the past side. That is the picture of `:930`.

## Hypothesis checklist

| paper | here |
|---|---|
| a quasilinear wave equation (4.61) (`:808–812`) | ✓ `g` smooth, Lorentz metric valued for all `(u, du)`; `F = 0` |
| initial data on a connected hypersurface `S` (`:814`) | ✓ `WaveData`: `S` the image of a smooth embedding of a connected open subset `O` of `ℝ^d`, spacelike |
| « there does not exist any UGHD » | ✓ no GHD, whatever its domain and its time orientation, is a UGHD; and there is a GHD, so it is not for want of a development |
| UGHD (`:1053`) | ✓ `WaveData.IsUniqueGHD` |

## SCOPE (disclosed)

* **`S` is not a closed subset of `ℝ^{d+1}`**: the spiral accumulates at the origin (`spiralData_surface_not_isClosed`), the bounded `S` has an edge. The paper asks
  only « a connected hypersurface » (`:814`) and takes itself data on relatively compact open pieces `S_p` of a hypersurface (`:843`, `:1012`), and on a hypersurface that winds round in `ℝ × (B_2 ∖ B_1)` (`:930`). Against the reading: `:930` calls
  for assumptions on `S` like achronality, and Theorem 4.79, whose analogue the conjecture is about, has an m-acausal `S`. For a closed `S` nothing is proved in this module; see `Lorentz.NoUGHDLine` for `d = 1` and
  `Lorentz.NoUGHDFlat` for every `d ≥ 1`.
* For `d > 1` the equation is not the product of the one of the plane with a Euclidean factor: `g` depends on `du` too, so that the metrics of the solutions
  are conformally flat (`Lorentz.NoUGHD.Coil`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

/-! ### The plane -/

/-- **Conjecture 4.81 read literally, in the plane, with the data of the logarithmic spiral**, which is not closed: `g` depends on `u` only. -/
theorem ers_conjecture_4_81_plane :
    ContDiff ℝ ∞ (fun p : ℝ × (ℂ →L[ℝ] ℝ) ↦ spiralG p.1 p.2) ∧ (∀ a p, IsLorentzForm (spiralG a p)) ∧ IsConnected spiralData.surface ∧
      (∃ U u, spiralData.IsGHD (fun _ _ ↦ 0) U u) ∧ ¬ ∃ U u, spiralData.IsUniqueGHD (fun _ _ ↦ 0) U u :=
  ⟨contDiff_spiralG, spiralG_isLorentzForm, isConnected_range spiralData.isEmbedding.continuous,
    ⟨_, _, spiralData_isGHD (a := -1) (b := 3) (by norm_num) (by norm_num) (by norm_num)⟩, fun ⟨U, u, h⟩ ↦ spiralData_not_isUniqueGHD U u h⟩

/-- **The third development of `:821`**: `v : V → ℝ` a common development of two GHDs; a third GHD differs from both at a point of `V`. -/
theorem spiral_third_development {U₁ U₂ W : Opens ℂ} {u₁ u₂ v : ℂ → ℝ} (hW₁ : W ≤ U₁) (hW₂ : W ≤ U₂)
    (hv : spiralData.IsGHD (fun _ _ ↦ 0) W v) (h₁ : EqOn v u₁ W) (h₂ : EqOn v u₂ W) :
    ∃ (U₃ : Opens ℂ) (u₃ : ℂ → ℝ), spiralData.IsGHD (fun _ _ ↦ 0) U₃ u₃ ∧
      ∃ x ∈ W ⊓ U₃, x ∈ U₁ ⊓ U₂ ∧ u₁ x = u₂ x ∧ u₃ x ≠ u₁ x := by
  obtain ⟨δ, -, h', z, -, hz, hne⟩ := spiralData_exists_ne hv 0 univ_mem
  exact ⟨_, _, h', z, hz, ⟨hW₁ hz.1, hW₂ hz.1⟩, (h₁ hz.1).symm.trans (h₂ hz.1), fun H ↦ hne ((h₁ hz.1).trans H.symm)⟩

/-! ### Every dimension -/

/-- **Conjecture 4.81 read literally, on `ℝ^{d+1}`, `d ≥ 1`, with the properties of the equation and of the data.** `S` winds round and is not closed. -/
theorem exists_data_no_ughd (d : ℕ) (hd : 1 ≤ d) :
    ∃ g : ℝ → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ,
      -- the equation: smooth, Lorentz metric valued, neither subluminal nor superluminal
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) ↦ g p.1 p.2) ∧ (∀ a p, IsLorentzForm (g a p)) ∧
      (∀ m : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ, IsLorentzForm m →
        (∃ a p v, v ≠ 0 ∧ g a p v v ≤ 0 ∧ 0 < m v v) ∧ ∃ a p v, v ≠ 0 ∧ m v v ≤ 0 ∧ 0 < g a p v v) ∧
      ∃ (O : Opens (EuclideanSpace ℝ (Fin d))) (D : WaveData g (EuclideanSpace ℝ (Fin d)) O),
        -- the hypersurface: connected, bounded; the data extend across its edge
        IsConnected D.surface ∧ IsCompact (closure D.surface) ∧
        (∃ U₀ u₀, IsSolution g (fun _ _ ↦ 0) U₀ u₀ ∧ closure D.surface ⊆ U₀ ∧
          ∀ y, D.val y = u₀ (D.emb y) ∧ D.form y = fderiv ℝ u₀ (D.emb y)) ∧
        -- there is a GHD, and no UGHD
        (∃ U u, D.IsGHD (fun _ _ ↦ 0) U u) ∧ (¬ ∃ U u, D.IsUniqueGHD (fun _ _ ↦ 0) U u) ∧
        -- no neighbourhood of `S` on which the solution is uniquely defined
        ∀ N : Opens (EuclideanSpace ℝ (Fin (d + 1))), D.surface ⊆ N → ∃ U₁ u₁ U₂ u₂, D.IsGHD (fun _ _ ↦ 0) U₁ u₁ ∧
          D.IsGHD (fun _ _ ↦ 0) U₂ u₂ ∧ ∃ x ∈ N, x ∈ U₁ ⊓ U₂ ∧ u₁ x ≠ u₂ x := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  let X := EuclideanSpace ℝ (Fin n)
  let L : EuclideanSpace ℝ (Fin (n + 1 + 1)) ≃L[ℝ] ℂ × X :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; ring)
  have hW : finrank ℝ (WithLp 2 (ℝ × X)) = n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × X)).finrank_eq, finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  let θ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × X) := ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × X))).reindex (finCongr hW)).repr.symm
  let O : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 13, Metric.isOpen_ball⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ O := Metric.mem_ball_self (by norm_num)
  have hturn : ‖coilTurn θ‖ = 8 := by
    rw [coilTurn, θ.symm.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), WithLp.prod_norm_sq_eq_of_L2]
    norm_num
  have hball : Metric.closedBall ((0 : EuclideanSpace ℝ (Fin (n + 1))) - coilTurn θ) 4 ⊆ O := fun y hy ↦ by
    have h1 : ‖y‖ ≤ 4 + 8 := by
      have h2 := Metric.mem_closedBall.1 hy
      rw [zero_sub, dist_eq_norm, sub_neg_eq_add] at h2
      calc ‖y‖ = ‖(y + coilTurn θ) - coilTurn θ‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖y + coilTurn θ‖ + ‖coilTurn θ‖ := norm_sub_le _ _
        _ ≤ 4 + 8 := by rw [hturn]; linarith
    change y ∈ Metric.ball 0 13
    rw [mem_ball_zero_iff]; linarith
  haveI : ConnectedSpace O := isConnected_iff_connectedSpace.1 ((convex_ball _ _).isConnected ⟨0, h0⟩)
  have hK : IsCompact ((fun y ↦ coilMap L θ (0, y)) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 13) :=
    (isCompact_closedBall _ _).image ((contDiff_coilMap L θ).continuous.comp (by fun_prop))
  have hcl : closure (coilData L θ O).surface ⊆ (fun y ↦ coilMap L θ (0, y)) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 13 :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact ⟨y, Metric.ball_subset_closedBall y.2, rfl⟩) hK.isClosed
  have hG := coilData_isGHD L θ (O := O) (a := -1) (b := 3) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨coilG L, contDiff_coilG L, coilG_isLorentzForm L, fun m hm ↦ ⟨coilG_not_subluminal L hm, coilG_not_superluminal L hm⟩, O, coilData L θ O,
    isConnected_range (coilData L θ O).isEmbedding.continuous, hK.of_isClosed_subset isClosed_closure hcl,
    ⟨coilDom L θ ⊤ (-1) 3, coilU L (-1) 3, coilU_isSolution L θ (by norm_num), fun x hx ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩⟩, ⟨_, _, hG⟩,
    fun ⟨U, u, h⟩ ↦ coilData_not_isUniqueGHD L θ h0 hball U u h, fun N hN ↦ ?_⟩
  · obtain ⟨y, -, rfl⟩ := hcl hx
    exact ⟨(0, y), zero_mem_depSlab (by norm_num) (by norm_num) trivial, rfl⟩
  · obtain ⟨δ, -, h', z, hz⟩ := coilData_exists_ne L θ hG ⟨0, h0⟩ hball (N.isOpen.mem_nhds (hN ⟨⟨0, h0⟩, rfl⟩))
    exact ⟨_, _, _, _, hG, h', z, hz⟩

/-- **The printed sentence of ERS, Conjecture 4.81** (`ghd_02_19.tex:1077–1081`), on `ℝ^{d+1}` for every `d ≥ 1`, **a hypersurface not being asked to be closed** (in the proof it winds round
and is not closed; the statement does not say so). There are a quasilinear wave equation
`g^{μν}(u, du) ∂_μ ∂_ν u = F(u, du)`, `g` smooth and Lorentz metric valued, `F` smooth, `F(0, 0) = 0`, and initial data for it on a connected hypersurface, that have a
globally hyperbolic development and no unique globally hyperbolic development. The scenario of the authors' Figure 16, with a straight `S`, is not settled by it, but by
`ers_conjecture_4_81_line`, for `d = 1`, and `ers_conjecture_4_81_flat`, for every `d ≥ 1`. -/
theorem ers_conjecture_4_81_winding (d : ℕ) (hd : 1 ≤ d) :
    ∃ (g : ℝ → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ)
      (F : ℝ → (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) → ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) ↦ g p.1 p.2) ∧ (∀ a p, IsLorentzForm (g a p)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) ↦ F p.1 p.2) ∧ F 0 0 = 0 ∧
      ∃ (O : Opens (EuclideanSpace ℝ (Fin d))) (D : WaveData g (EuclideanSpace ℝ (Fin d)) O),
        IsConnected D.surface ∧ (∃ U u, D.IsGHD F U u) ∧ ¬ ∃ U u, D.IsUniqueGHD F U u := by
  obtain ⟨g, h1, h2, -, O, D, h3, -, -, h4, h5, -⟩ := exists_data_no_ughd d hd
  exact ⟨g, fun _ _ ↦ 0, h1, h2, contDiff_const, rfl, O, D, h3, h4, h5⟩

end Quasilinear

end Lorentz
