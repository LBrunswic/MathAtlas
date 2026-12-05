import GX.BBS.HSIsotropicFoliation
import GX.BBS.HSRemarkReadings
import GX.BBS.HSDegree

/-!
# The isotropic directions at a space-like apex: `k` points of the link per direction in degree `2k`

Research target `T-bbs-ds-isotropic-apex-dirs` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N49 § 2), item (i) of `T-bbs-ds-isotropic-spacelike` read at the link, BBS § 5.2,
`papers/bbs/legacy/labeled/colI_v1.tex` l.2026–2028. No ledger label of its own: pseudo-label
`BBS:l2027:isotropic-apex-dirs`, **not marked** (the master records research results).

> Since we assume that $\Sigma$ is causal, space-like singularities have degree $2$, and these
> foliations extend continuously on sigularities (but not differentially) as regular oriented
> foliations. (l.2027–2028)

> Finally, observe that the extremities of the arcs $i^\pm(\ell(p))$ are precisely the fixed
> points of $\Gamma_p$. (l.840)

## Main declarations

* **At a point `p ∈ dS²`.** `GX.isoLinkDirs ε p ⊆ ℓ(p)`: the two directions
  `[± isoDir ε p]` of the `ε`-isotropic line at `p`. They are two points (`GX.ncard_isoLinkDirs`),
  the two labels are disjoint (`GX.disjoint_isoLinkDirs`), each point is fixed by every
  `A ∈ Γ_p` (`GX.smul_eq_of_mem_isoLinkDirs`), and the four together are exactly the fixed points
  of `Γ_p`, the extremities of l.840 (`GX.isoLinkDirs_union_eq_fixedPoints`).
* **The HS² half.** For a lift `w ⊥ p` of a direction and `0 < t < π/2`, the point at angle `t`
  of the segment from `p` lies on the `ε`-leaf of `p` iff the direction is `ε`-isotropic
  (`GX.arcPt_mem_isoLeaf_iff`). The forward implication holds for every lift and every
  `0 < t < π` (`GX.dirOf_mem_isoLinkDirs_of_arcPt_mem_isoLeaf`), the converse for every lift near
  `t = 0⁺` (`GX.eventually_arcPt_mem_isoLeaf_iff`), and not for every lift at a fixed `t`
  (`GX.exists_lift_arcPt_not_mem_isoLeaf`, SCOPE (b)).
* **On a `(Γ_p, ℓ(p))`-circle** `C`. `GX.GammaLinkCircle.chartFiber C σ` (the points whose chart
  value is `σ`) and `GX.GammaLinkCircle.isoL C ε` (whose chart value is `ε`-isotropic); both are
  chart-independent, `chartFiber C σ` when `σ` is fixed by `Γ_p` (`GX.GammaLinkCircle.mem_chartFiber_iff_of_mem_maximalAtlas`,
  `GX.GammaLinkCircle.mem_isoL_iff_of_mem_maximalAtlas`) and pulled back by every developing map
  (`GX.GammaLinkCircle.IsDevAlong.preimage_isoLinkDirs`).
* **The count.** For a lifted developing pair with holonomy `δ^{2k} g`, `k ≥ 1`, `g` with a fixed
  point (degree `2k`), every `Γ_p`-fixed direction is the chart value of exactly `k` points of `L`
  (`GX.GammaLinkCircle.IsLiftedDev.ncard_chartFiber`, at every `p`). At `p ∈ dS²`:
  `GX.GammaLinkCircle.IsLiftedDev.ncard_isoL` (`2k` points, `k` future and `k` past), and in
  degree `2` exactly one future and one past point
  (`GX.GammaLinkCircle.IsLiftedDev.existsUnique_isoL_of_degree_two`).
* **Instances.** `GX.isoLinkDirs_instance` (at `GX.SingularHSStructure.isoBasePt`); `GX.exists_isoL_ncard_two`
  (a positive and a negative space-like link of degree `2`, both labels); `GX.exists_isoL_ncard_four`
  (degree `4`); `GX.exists_isoL_ncard_regular` (the `1`-fold cover of the regular link).

## Hypothesis checklist

| note (N49 § 2) | here |
|---|---|
| `isoLinkDirs ε p`, `p ∈ dS²`, `ε² = 1` | ✓ as stated |
| two distinct points, disjoint from `isoLinkDirs (−ε)`, fixed by `Γ_p` | ✓ |
| `arcPt p w t ∈ isoLeaf ε p ↔ dirOf p w ∈ isoLinkDirs ε p` for `0 < t < π/2`, `tpMk p w ≠ 0` | ⚠ needs the lift `w ⊥ p` (or `t` small depending on `w`): SCOPE (b) |
| `isoL`, chart-invariant, `d⁻¹ isoLinkDirs = E⁻¹ isoL` | ✓ (`p ∈ dS²`, `ε² = 1`) |
| `ncard (isoL ε) = 2k`, `k` of each label | ✓; the per-label count at every `p` and every `Γ_p`-fixed direction |
| no orientation of `θ` | ✓ `IsOrientedTangent` is not used |

## SCOPE (disclosed)

* **(a) Definitional choices (DEC-213).** `isoL` is read through the chart value, as `iPlusL`
  (IPm). The future point of a label is the one developing onto `[isoDir ε p]`
  (`isoDir` is future null), the past one onto `[−isoDir ε p]`.
* **(b) The HS² half needs the lift.** `dirOf p w` depends only on the class of `w` mod `ℝ p`,
  while `arcPt p w t` depends on `w`: for `w = n − M p`, `n = isoDir ε p`, `M > cot t`, the arc
  point is `[(cos t − M sin t) p + sin t · n]`, on the leaf of `−p`, not of `p`. The note's
  statement holds for the lift `w ⊥ p` and for every lift near `t = 0⁺`.
* **(c) Not here.** Items (ii) and (iii) of `T-bbs-ds-isotropic-spacelike`: the leaf relation
  extended by the apex and a foliation chart at the apex.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on
`GX.BBS.HSIsotropicFoliation` (hence `GX.BBS.HSIsotropic`), `GX.BBS.HSRemarkReadings`,
`GX.BBS.HSDegree` (no `Causal.*` import, DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-! ### The isotropic directions of `ℓ(p)` at `p ∈ dS²` -/

section Dirs

variable {ε : ℝ} {p : HS 2}

/-- **The `ε`-isotropic directions at `p`**: the two directions `[± isoDir ε p]` of `ℓ(p)` along
the `ε`-isotropic line through `p`. -/
def isoLinkDirs (ε : ℝ) (p : HS 2) : Set (Link p) :=
  {dirOf p (isoDir ε (p : Causal.Minkowski 2)), dirOf p (-isoDir ε (p : Causal.Minkowski 2))}

theorem tpMk_smul' (p : HS 2) (c : ℝ) (w : Causal.Minkowski 2) : tpMk p (c • w) = c • tpMk p w :=
  Submodule.Quotient.mk_smul _ _ _

theorem tpMk_neg' (p : HS 2) (w : Causal.Minkowski 2) : tpMk p (-w) = -tpMk p w :=
  Submodule.Quotient.mk_neg _

theorem tpMk_isoDir_ne_zero (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) :
    tpMk p (isoDir ε (p : Causal.Minkowski 2)) ≠ 0 := by
  have hq := minkQ_pos_of_mem_deSitter hp
  intro h
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h
  have hB := (isIsoNull_isoDir hε hq).2.2.2
  rw [hc, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB] at hB
  have hc0 : c = 0 := (mul_eq_zero.1 hB).resolve_right hq.ne'
  exact isoDir_ne_zero ε _ (by rw [hc, hc0, zero_smul])

theorem tpMk_neg_isoDir_ne_zero (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) :
    tpMk p (-isoDir ε (p : Causal.Minkowski 2)) ≠ 0 := by
  rw [tpMk_neg']
  exact neg_ne_zero.2 (tpMk_isoDir_ne_zero hε hp)

/-- Two directions of `ℓ(p)` are equal iff their lifts are positively proportional mod `ℝ p`. -/
theorem exists_pos_smul_of_dirOf_eq {v w : Causal.Minkowski 2} (hv : tpMk p v ≠ 0)
    (hw : tpMk p w ≠ 0) (h : dirOf p v = dirOf p w) :
    ∃ c : ℝ, 0 < c ∧ tpMk p v = tpMk p (c • w) := by
  have h1 := congrArg (fun σ : Link p => (σ : TpHS p)) h
  simp only [coe_dirOf p hv, coe_dirOf p hw] at h1
  refine ⟨‖tpMk p v‖ * ‖tpMk p w‖⁻¹, mul_pos (norm_pos_iff.2 hv) (inv_pos.2 (norm_pos_iff.2 hw)), ?_⟩
  rw [show tpMk p ((‖tpMk p v‖ * ‖tpMk p w‖⁻¹) • w) =
      (‖tpMk p v‖ * ‖tpMk p w‖⁻¹) • tpMk p w from Submodule.Quotient.mk_smul _ _ _,
    mul_smul, ← h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

/-- **Orthogonal lifts**: two directions with lifts orthogonal to a non-null `p` are equal iff the
lifts are positively proportional. -/
theorem eq_smul_of_dirOf_eq_of_minkB (hp : Causal.Flat.minkQ (p : Causal.Minkowski 2) ≠ 0)
    {v w : Causal.Minkowski 2} (hv : tpMk p v ≠ 0) (hw : tpMk p w ≠ 0)
    (hBv : Causal.Flat.minkB (p : Causal.Minkowski 2) v = 0)
    (hBw : Causal.Flat.minkB (p : Causal.Minkowski 2) w = 0) (h : dirOf p v = dirOf p w) :
    ∃ c : ℝ, 0 < c ∧ v = c • w := by
  obtain ⟨c, hc, hvw⟩ := exists_pos_smul_of_dirOf_eq hv hw h
  obtain ⟨m, hm⟩ := (tpMk_eq_tpMk_iff p).1 hvw
  have h2 := congrArg (Causal.Flat.minkB (p : Causal.Minkowski 2)) hm
  rw [hBv, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right,
    hBw, ← Causal.Flat.minkQ_eq_minkB] at h2
  have hm0 : m = 0 := by
    have : m * Causal.Flat.minkQ (p : Causal.Minkowski 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hp
  exact ⟨c, hc, by rw [hm, hm0, zero_smul, add_zero]⟩

theorem dirOf_isoDir_ne_neg (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) :
    dirOf p (isoDir ε (p : Causal.Minkowski 2)) ≠ dirOf p (-isoDir ε (p : Causal.Minkowski 2)) := by
  rw [dirOf_neg p (tpMk_isoDir_ne_zero hε hp)]
  exact (neg_ne_self_link p _).symm

/-- No multiple of `isoDir ε p` has the direction of a multiple of `isoDir (−ε) p`. -/
theorem dirOf_smul_isoDir_ne (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    dirOf p (a • isoDir ε (p : Causal.Minkowski 2)) ≠
      dirOf p (b • isoDir (-ε) (p : Causal.Minkowski 2)) := by
  intro h
  have hq := minkQ_pos_of_mem_deSitter hp
  have hε' : (-ε) ^ 2 = 1 := by rw [neg_sq]; exact hε
  have h1 : tpMk p (a • isoDir ε (p : Causal.Minkowski 2)) ≠ 0 := by
    rw [tpMk_smul']; exact smul_ne_zero ha (tpMk_isoDir_ne_zero hε hp)
  have h2 : tpMk p (b • isoDir (-ε) (p : Causal.Minkowski 2)) ≠ 0 := by
    rw [tpMk_smul']; exact smul_ne_zero hb (tpMk_isoDir_ne_zero hε' hp)
  obtain ⟨c, -, hv⟩ := eq_smul_of_dirOf_eq_of_minkB hq.ne' h1 h2
    (by rw [Causal.Flat.minkB_smul_right, (isIsoNull_isoDir hε hq).2.2.2, mul_zero])
    (by rw [Causal.Flat.minkB_smul_right, (isIsoNull_isoDir hε' hq).2.2.2, mul_zero]) h
  have hfst := congrArg Prod.fst hv
  simp only [Prod.smul_fst, isoDir_fst, smul_eq_mul, mul_one] at hfst
  have he : isoDir ε (p : Causal.Minkowski 2) = isoDir (-ε) (p : Causal.Minkowski 2) := by
    rw [smul_smul, ← hfst] at hv
    exact smul_right_injective _ ha hv
  rcases eq_one_or_neg_one hε with rfl | rfl
  · exact isoDir_ray_ne hq 1 (by rw [one_smul]; exact he)
  · rw [neg_neg] at he
    exact isoDir_ray_ne hq 1 (by rw [one_smul]; exact he.symm)

/-- **Two points.** -/
theorem ncard_isoLinkDirs (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) :
    (isoLinkDirs ε p).ncard = 2 := by
  exact Set.ncard_pair (dirOf_isoDir_ne_neg hε hp)

/-- **The two labels are disjoint.** -/
theorem disjoint_isoLinkDirs (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) :
    Disjoint (isoLinkDirs ε p) (isoLinkDirs (-ε) p) := by
  have e1 : ∀ e : ℝ, dirOf p (isoDir e (p : Causal.Minkowski 2)) =
      dirOf p ((1 : ℝ) • isoDir e (p : Causal.Minkowski 2)) := fun e => by rw [one_smul]
  have e2 : ∀ e : ℝ, dirOf p (-isoDir e (p : Causal.Minkowski 2)) =
      dirOf p ((-1 : ℝ) • isoDir e (p : Causal.Minkowski 2)) := fun e => by rw [neg_one_smul]
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have h2 : (-1 : ℝ) ≠ 0 := by norm_num
  refine Set.disjoint_left.2 fun σ hσ hσ' => ?_
  simp only [isoLinkDirs, mem_insert_iff, mem_singleton_iff] at hσ hσ'
  rcases hσ with rfl | rfl <;> rcases hσ' with h | h
  · exact dirOf_smul_isoDir_ne hε hp h1 h1 (by rw [← e1, ← e1]; exact h)
  · exact dirOf_smul_isoDir_ne hε hp h1 h2 (by rw [← e1, ← e2]; exact h)
  · exact dirOf_smul_isoDir_ne hε hp h2 h1 (by rw [← e2, ← e1]; exact h)
  · exact dirOf_smul_isoDir_ne hε hp h2 h2 (by rw [← e2, ← e2]; exact h)

/-- **Each isotropic direction is fixed by `Γ_p`.** -/
theorem smul_eq_of_mem_isoLinkDirs (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {σ : Link p} (hσ : σ ∈ isoLinkDirs ε p) (A : GammaP p) : A • σ = σ := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hn := isIsoNull_isoDir hε hq
  have key : ∀ w : Causal.Minkowski 2, tpMk p w ≠ 0 → Causal.Flat.minkQ w = 0 →
      Causal.Flat.minkB (p : Causal.Minkowski 2) w = 0 →
        Causal.Flat.minkQ (dsProj p (dirOf p w : TpHS p)) = 0 := fun w hw hQ hB => by
    rw [dsProj_dirOf p hw, perpLin_apply, hB, zero_smul, sub_zero, Causal.Flat.minkQ_smul,
      Causal.Flat.minkQ_smul, hQ]
    ring
  apply smul_eq_of_deSitter hp
  rcases hσ with rfl | hσ
  · exact key _ (tpMk_isoDir_ne_zero hε hp) hn.2.1 hn.2.2.2
  · rw [mem_singleton_iff] at hσ
    subst hσ
    exact key _ (tpMk_neg_isoDir_ne_zero hε hp) (by rw [Causal.Flat.minkQ_neg, hn.2.1])
      (by rw [Causal.Flat.minkB_neg_right, hn.2.2.2, neg_zero])

/-- **The extremities of l.840**: the four isotropic directions are exactly the fixed points of
`Γ_p`. -/
theorem isoLinkDirs_union_eq_fixedPoints (hp : p ∈ HS.piece 2 .deSitter) :
    isoLinkDirs 1 p ∪ isoLinkDirs (-1) p = {σ : Link p | ∀ A : GammaP p, A • σ = σ} := by
  have hq := minkQ_pos_of_mem_deSitter hp
  refine Set.Subset.antisymm ?_ fun σ hσ => ?_
  · rintro σ (hσ | hσ) A
    · exact smul_eq_of_mem_isoLinkDirs (one_pow 2) hp hσ A
    · exact smul_eq_of_mem_isoLinkDirs neg_one_sq hp hσ A
  have h0 : Causal.Flat.minkQ (dsProj p σ) = 0 := fixedPoints_subset_of_deSitter hp hσ
  set u := dsProj p σ with hu
  have hu0 : u ≠ 0 := dsProj_ne_zero p hq.ne' σ
  have hBu : Causal.Flat.minkB (p : Causal.Minkowski 2) u = 0 := minkB_dsProj p σ
  -- `σ` is the direction of `u`
  have hT : tpMk p ((Causal.Flat.minkQ (p : Causal.Minkowski 2))⁻¹ • u) = σ := by
    apply dsProj_injective p hq.ne'
    rw [dsProj_mk, map_smul, perpLin_apply, hBu, zero_smul, sub_zero, smul_smul,
      inv_mul_cancel₀ hq.ne', one_smul]
  have huT : tpMk p u ≠ 0 := by
    intro h
    apply raySphere_ne_zero σ
    rw [← hT, tpMk_smul']
    exact (congrArg _ h).trans (smul_zero _)
  have hσu : dirOf p u = σ := by
    rw [← dirOf_smul_of_pos p huT (inv_pos.2 hq)]
    exact dirOf_eq p hT
  have hu1 : u.1 ≠ 0 := fun h => hu0 (Causal.Flat.eq_zero_of_fst_eq_zero h h0.le)
  have hcases : ∀ v : Causal.Minkowski 2, 0 < v.1 → Causal.Flat.minkQ v = 0 →
      Causal.Flat.minkB (p : Causal.Minkowski 2) v = 0 →
        (∃ c : ℝ, 0 < c ∧ v = c • isoDir 1 (p : Causal.Minkowski 2)) ∨
          ∃ c : ℝ, 0 < c ∧ v = c • isoDir (-1) (p : Causal.Minkowski 2) :=
    fun v hv1 hvQ hvB => isIsoNull_cases hq ⟨⟨hv1.le, hvQ.le⟩, hvQ,
      fun h => by rw [h] at hv1; exact lt_irrefl _ hv1, hvB⟩
  rcases lt_or_gt_of_ne hu1 with hneg | hpos
  · have hv1 : 0 < (-u).1 := by simp only [Prod.fst_neg]; linarith
    rcases hcases (-u) hv1 (by rw [Causal.Flat.minkQ_neg, h0])
        (by rw [Causal.Flat.minkB_neg_right, hBu, neg_zero]) with ⟨c, hc, hcu⟩ | ⟨c, hc, hcu⟩
    · left; right
      rw [mem_singleton_iff, ← hσu,
        show u = c • -isoDir 1 (p : Causal.Minkowski 2) by rw [smul_neg, ← hcu, neg_neg],
        dirOf_smul_of_pos p (tpMk_neg_isoDir_ne_zero (one_pow 2) hp) hc]
    · right; right
      rw [mem_singleton_iff, ← hσu,
        show u = c • -isoDir (-1) (p : Causal.Minkowski 2) by rw [smul_neg, ← hcu, neg_neg],
        dirOf_smul_of_pos p (tpMk_neg_isoDir_ne_zero neg_one_sq hp) hc]
  · rcases hcases u hpos h0 hBu with ⟨c, hc, hcu⟩ | ⟨c, hc, hcu⟩
    · left; left
      rw [← hσu, hcu, dirOf_smul_of_pos p (tpMk_isoDir_ne_zero (one_pow 2) hp) hc]
    · right; left
      rw [← hσu, hcu, dirOf_smul_of_pos p (tpMk_isoDir_ne_zero neg_one_sq hp) hc]

/-- **An instance**: at `p₀ = [(0, 1, 0)] ∈ dS²`, both labels give two directions. -/
theorem isoLinkDirs_instance :
    (isoLinkDirs 1 SingularHSStructure.isoBasePt).ncard = 2 ∧ (isoLinkDirs (-1) SingularHSStructure.isoBasePt).ncard = 2 :=
  ⟨ncard_isoLinkDirs (one_pow 2) SingularHSStructure.isoBasePt_mem, ncard_isoLinkDirs neg_one_sq SingularHSStructure.isoBasePt_mem⟩

end Dirs

/-! ### The HS² half: the segments from `p` along the isotropic directions -/

section Arc

variable {ε : ℝ} {p : HS 2}

/-- **A segment along an isotropic lift is on the leaf**: if `w = b n + a p`, `n = isoDir ε p`, and
`cos t + a sin t > 0`, the point at angle `t` lies on the `ε`-leaf of `p`. -/
theorem arcPt_mem_isoLeaf_of_eq (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {w : Causal.Minkowski 2} {a b t : ℝ}
    (hw : w = b • isoDir ε (p : Causal.Minkowski 2) + a • (p : Causal.Minkowski 2))
    (hpos : 0 < Real.cos t + a * Real.sin t) : arcPt p w t ∈ isoLeaf ε p := by
  set K := Real.cos t + a * Real.sin t
  set n := isoDir ε (p : Causal.Minkowski 2)
  refine ⟨b * Real.sin t / K, ?_⟩
  have hv0 := add_smul_ne_zero (p := p) (tpMk_isoDir_ne_zero hε hp) (b * Real.sin t / K)
  have hK : K * (b * Real.sin t / K) = b * Real.sin t := by field_simp
  have he : arcVec p w t = K • ((p : Causal.Minkowski 2) + (b * Real.sin t / K) • n) := by
    rw [arcVec, hw, smul_add (K : ℝ), smul_smul, hK]
    module
  show _ = rayNormalize p (arcVec p w t)
  rw [he, rayNormalize_smul_of_pos _ hv0 hpos]

/-- **Forward, for every lift**: a point at angle `t ∈ (0, π)` on the segment of direction
`[w]` lying on the `ε`-leaf of `p` has an `ε`-isotropic direction. -/
theorem dirOf_mem_isoLinkDirs_of_arcPt_mem_isoLeaf (hε : ε ^ 2 = 1)
    (hp : p ∈ HS.piece 2 .deSitter) {w : Causal.Minkowski 2} (hw : tpMk p w ≠ 0) {t : ℝ}
    (ht0 : 0 < t) (ht : t < Real.pi) (h : arcPt p w t ∈ isoLeaf ε p) :
    dirOf p w ∈ isoLinkDirs ε p := by
  obtain ⟨s, hs⟩ := h
  set n := isoDir ε (p : Causal.Minkowski 2)
  have hn := tpMk_isoDir_ne_zero hε hp
  have hv0 := add_smul_ne_zero (p := p) hn s
  set v := (p : Causal.Minkowski 2) + s • n
  have hpt : ((arcPt p w t : HS 2) : Causal.Minkowski 2) = ‖v‖⁻¹ • v := by
    rw [← hs, coe_rayNormalize _ hv0]
  have hT : tpMk p ((arcPt p w t : HS 2) : Causal.Minkowski 2) = tpMk p ((‖v‖⁻¹ * s) • n) := by
    rw [hpt, tpMk_eq_tpMk_iff]
    exact ⟨‖v‖⁻¹, by simp only [v]; rw [smul_add, smul_smul]; abel⟩
  have hne := tpMk_arcPt_ne_zero p hw ht0 ht
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hne
    rw [hT, mul_zero, zero_smul]; exact Submodule.Quotient.mk_zero _
  have hv : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  rw [← dirOf_arcPt p hw ht0 ht, dirOf_congr p hT]
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · right
    rw [mem_singleton_iff, show (‖v‖⁻¹ * s) • n = (-(‖v‖⁻¹ * s)) • -n by rw [smul_neg, neg_smul, neg_neg],
      dirOf_smul_of_pos p (tpMk_neg_isoDir_ne_zero hε hp) (by nlinarith)]
  · left
    exact dirOf_smul_of_pos p hn (mul_pos hv hpos)

/-- **The segments along the isotropic directions are the half-leaves** (lift `w ⊥ p`,
`0 < t < π/2`). -/
theorem arcPt_mem_isoLeaf_iff (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {w : Causal.Minkowski 2} (hw : tpMk p w ≠ 0)
    (hB : Causal.Flat.minkB (p : Causal.Minkowski 2) w = 0) {t : ℝ} (ht0 : 0 < t)
    (ht : t < Real.pi / 2) : arcPt p w t ∈ isoLeaf ε p ↔ dirOf p w ∈ isoLinkDirs ε p := by
  refine ⟨dirOf_mem_isoLinkDirs_of_arcPt_mem_isoLeaf hε hp hw ht0 (by linarith [Real.pi_pos]),
    fun h => ?_⟩
  have hq := minkQ_pos_of_mem_deSitter hp
  have hn := isIsoNull_isoDir hε hq
  have hcos : 0 < Real.cos t + 0 * Real.sin t := by
    rw [zero_mul, add_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht⟩
  rcases h with h | h
  · obtain ⟨c, -, hc⟩ :=
      eq_smul_of_dirOf_eq_of_minkB hq.ne' hw (tpMk_isoDir_ne_zero hε hp) hB hn.2.2.2 h
    exact arcPt_mem_isoLeaf_of_eq hε hp (b := c) (by rw [hc, zero_smul, add_zero]) hcos
  · rw [mem_singleton_iff] at h
    obtain ⟨c, -, hc⟩ := eq_smul_of_dirOf_eq_of_minkB hq.ne' hw (tpMk_neg_isoDir_ne_zero hε hp) hB
      (by rw [Causal.Flat.minkB_neg_right, hn.2.2.2, neg_zero]) h
    exact arcPt_mem_isoLeaf_of_eq hε hp (b := -c)
      (by rw [hc, zero_smul, add_zero, smul_neg, neg_smul]) hcos

/-- **For every lift, near `t = 0⁺`.** -/
theorem eventually_arcPt_mem_isoLeaf_iff (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {w : Causal.Minkowski 2} (hw : tpMk p w ≠ 0) :
    ∀ᶠ t in 𝓝[>] 0, arcPt p w t ∈ isoLeaf ε p ↔ dirOf p w ∈ isoLinkDirs ε p := by
  by_cases h : dirOf p w ∈ isoLinkDirs ε p
  · obtain ⟨b, a, hwab⟩ : ∃ b a : ℝ,
        w = b • isoDir ε (p : Causal.Minkowski 2) + a • (p : Causal.Minkowski 2) := by
      rcases h with h | h
      · obtain ⟨c, -, hc⟩ := exists_pos_smul_of_dirOf_eq hw (tpMk_isoDir_ne_zero hε hp) h
        obtain ⟨m, hm⟩ := (tpMk_eq_tpMk_iff p).1 hc
        exact ⟨c, m, hm⟩
      · rw [mem_singleton_iff] at h
        obtain ⟨c, -, hc⟩ := exists_pos_smul_of_dirOf_eq hw (tpMk_neg_isoDir_ne_zero hε hp) h
        obtain ⟨m, hm⟩ := (tpMk_eq_tpMk_iff p).1 hc
        exact ⟨-c, m, by rw [hm, smul_neg, neg_smul]⟩
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.cos t + a * Real.sin t := by
      have hc : Continuous fun t => Real.cos t + a * Real.sin t := by fun_prop
      have h0 : (0 : ℝ) < Real.cos 0 + a * Real.sin 0 := by simp
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds h0))
    filter_upwards [hev] with t ht
    exact iff_of_true (arcPt_mem_isoLeaf_of_eq hε hp hwab ht) h
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    exact iff_of_false
      (fun h' => h (dirOf_mem_isoLinkDirs_of_arcPt_mem_isoLeaf hε hp hw ht.1 ht.2 h')) h

/-- **Not for every lift at a fixed `t`** (SCOPE (b)): `w = n − (cot t + 1) p` has an isotropic
direction, and its arc point at `t` is `[n − p]`, off the leaf of `p`. -/
theorem exists_lift_arcPt_not_mem_isoLeaf (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {t : ℝ} (ht0 : 0 < t) (ht : t < Real.pi / 2) :
    ∃ w : Causal.Minkowski 2, tpMk p w ≠ 0 ∧ dirOf p w ∈ isoLinkDirs ε p ∧
      arcPt p w t ∉ isoLeaf ε p := by
  have hq := minkQ_pos_of_mem_deSitter hp
  set n := isoDir ε (p : Causal.Minkowski 2)
  have hnB : Causal.Flat.minkB (p : Causal.Minkowski 2) n = 0 := (isIsoNull_isoDir hε hq).2.2.2
  have hn := tpMk_isoDir_ne_zero hε hp
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  set w := n - (Real.cos t / Real.sin t + 1) • (p : Causal.Minkowski 2)
  have hT : tpMk p w = tpMk p n :=
    (tpMk_eq_tpMk_iff p).2 ⟨-(Real.cos t / Real.sin t + 1), by rw [neg_smul, ← sub_eq_add_neg]⟩
  have hwT : tpMk p w ≠ 0 := by rw [hT]; exact hn
  refine ⟨w, hwT, Or.inl (dirOf_congr p hT), ?_⟩
  rintro ⟨s, hs⟩
  have hv1 := add_smul_ne_zero (p := p) hn s
  have hv2 := arcVec_ne_zero p hwT t
  have h1 := congrArg (fun τ : HS 2 => Causal.Flat.minkB (p : Causal.Minkowski 2) (τ : Causal.Minkowski 2)) hs
  simp only at h1
  rw [coe_rayNormalize _ hv1, arcPt, coe_rayNormalize _ hv2, Causal.Flat.minkB_smul_right,
    Causal.Flat.minkB_smul_right] at h1
  have hB1 : Causal.Flat.minkB (p : Causal.Minkowski 2) ((p : Causal.Minkowski 2) + s • n) =
      Causal.Flat.minkQ (p : Causal.Minkowski 2) := by
    rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, hnB, ← Causal.Flat.minkQ_eq_minkB]
    ring
  have hB2 : Causal.Flat.minkB (p : Causal.Minkowski 2) (arcVec p w t) =
      -(Real.sin t * Causal.Flat.minkQ (p : Causal.Minkowski 2)) := by
    have e : Real.sin t * (Real.cos t / Real.sin t + 1) = Real.cos t + Real.sin t := by field_simp
    have he : arcVec p w t = Real.sin t • n - Real.sin t • (p : Causal.Minkowski 2) := by
      rw [arcVec, smul_sub, smul_smul, e]
      module
    rw [he, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right,
      hnB, ← Causal.Flat.minkQ_eq_minkB]
    ring
  rw [hB1, hB2] at h1
  have i1 := inv_pos.2 (norm_pos_iff.2 hv1)
  have i2 := inv_pos.2 (norm_pos_iff.2 hv2)
  nlinarith [mul_pos i2 (mul_pos hsin hq), mul_pos i1 hq]

end Arc

/-! ### On a `(Γ_p, ℓ(p))`-circle -/

section Circle

variable {L : Type*} [TopologicalSpace L]

/-- The points of `L` whose chart value is `σ`. -/
def GammaLinkCircle.chartFiber (C : GammaLinkCircle L) (σ : Link C.pt) : Set L :=
  {x | @chartAt (Link C.pt) _ L _ C.atlas x x = σ}

/-- **The `ε`-isotropic points of `L`**: those whose chart value is an `ε`-isotropic direction. -/
def GammaLinkCircle.isoL (C : GammaLinkCircle L) (ε : ℝ) : Set L :=
  {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ isoLinkDirs ε C.pt}

variable {C : GammaLinkCircle L} {ε : ℝ}

/-- A set of directions all of whose points are fixed by `Γ_p` is `Γ_p`-invariant. -/
theorem smul_mem_iff_of_forall_fixed {p : HS 2} {S : Set (Link p)}
    (hS : ∀ σ ∈ S, ∀ A : GammaP p, A • σ = σ) (A : GammaP p) (τ : Link p) : A • τ ∈ S ↔ τ ∈ S := by
  constructor
  · intro h
    have e : τ = A • τ := by
      conv_lhs => rw [← inv_smul_smul A τ]
      exact hS _ h A⁻¹
    rw [e]; exact h
  · intro h
    rw [hS τ h A]; exact h

theorem GammaLinkCircle.isoL_eq_union (C : GammaLinkCircle L) (ε : ℝ) :
    C.isoL ε = C.chartFiber (dirOf C.pt (isoDir ε (C.pt : Causal.Minkowski 2))) ∪
      C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : Causal.Minkowski 2))) := by
  ext x
  simp only [GammaLinkCircle.isoL, GammaLinkCircle.chartFiber, isoLinkDirs, mem_setOf_eq,
    mem_union, mem_insert_iff, mem_singleton_iff]

theorem GammaLinkCircle.mem_chartFiber_iff_of_mem_maximalAtlas (C : GammaLinkCircle L)
    {σ : Link C.pt} (hσ : ∀ A : GammaP C.pt, A • σ = σ) {e : OpenPartialHomeomorph L (Link C.pt)}
    (he : e ∈ @StructureGroupoid.maximalAtlas (Link C.pt) L _ _ C.atlas
      (gxGroupoid (GammaP C.pt) (Link C.pt))) {x : L} (hx : x ∈ e.source) :
    x ∈ C.chartFiber σ ↔ e x = σ := by
  exact C.chart_mem_iff_of_mem_maximalAtlas (S := {σ})
    (smul_mem_iff_of_forall_fixed fun τ hτ A => by rw [mem_singleton_iff.1 hτ]; exact hσ A) he hx

/-- **`isoL` is chart-independent.** -/
theorem GammaLinkCircle.mem_isoL_iff_of_mem_maximalAtlas (C : GammaLinkCircle L)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph L (Link C.pt)}
    (he : e ∈ @StructureGroupoid.maximalAtlas (Link C.pt) L _ _ C.atlas
      (gxGroupoid (GammaP C.pt) (Link C.pt))) {x : L} (hx : x ∈ e.source) :
    x ∈ C.isoL ε ↔ e x ∈ isoLinkDirs ε C.pt := by
  exact C.chart_mem_iff_of_mem_maximalAtlas
    (smul_mem_iff_of_forall_fixed fun τ hτ A => smul_eq_of_mem_isoLinkDirs hε hp hτ A) he hx

variable {M : Type*} [TopologicalSpace M] {E : M → L} {d : M → Link C.pt}

theorem GammaLinkCircle.IsDevAlong.preimage_chartFiber (hd : C.IsDevAlong E d) {σ : Link C.pt}
    (hσ : ∀ A : GammaP C.pt, A • σ = σ) : d ⁻¹' {σ} = E ⁻¹' C.chartFiber σ := by
  exact hd.preimage_eq
    (smul_mem_iff_of_forall_fixed fun τ hτ A => by rw [mem_singleton_iff.1 hτ]; exact hσ A)

/-- **A developing map pulls back the isotropic directions to `isoL`.** -/
theorem GammaLinkCircle.IsDevAlong.preimage_isoLinkDirs (hd : C.IsDevAlong E d)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    d ⁻¹' isoLinkDirs ε C.pt = E ⁻¹' C.isoL ε := by
  exact hd.preimage_eq
    (smul_mem_iff_of_forall_fixed fun τ hτ A => smul_eq_of_mem_isoLinkDirs hε hp hτ A)

end Circle

/-! ### The count -/

section Count

/-- `{n ∈ ℤ | a ≤ y + 2n < a + 2k}` has `k` elements. -/
theorem ncard_int_two_mul_mem_Ico (a y : ℝ) (k : ℕ) :
    {n : ℤ | a ≤ y + 2 * n ∧ y + 2 * n < a + 2 * k}.ncard = k := by
  set c := ⌈(a - y) / 2⌉
  have e : {n : ℤ | a ≤ y + 2 * n ∧ y + 2 * n < a + 2 * k} = ↑(Finset.Ico c (c + k)) := by
    ext n
    simp only [mem_setOf_eq, Finset.coe_Ico, mem_Ico]
    have h1 : a ≤ y + 2 * n ↔ c ≤ n := by
      rw [Int.ceil_le]
      constructor <;> intro h <;> linarith
    have h2 : y + 2 * n < a + 2 * k ↔ n < c + k := by
      have e' : n < c + k ↔ n - k < c := by omega
      rw [e', Int.lt_ceil]
      push_cast
      constructor <;> intro h <;> linarith
    rw [h1, h2]
  rw [e, Set.ncard_coe_finset, Int.card_Ico]
  omega

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {g : GTilde} {k : ℕ} {ε : ℝ}

/-- **The count, at every `p`**: in degree `2k` (`k ≥ 1`), a `Γ_p`-fixed direction is the chart
value of exactly `k` points of `L`. -/
theorem GammaLinkCircle.IsLiftedDev.ncard_chartFiber
    (h : C.IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g)) (hk : 1 ≤ k) (hg : ∃ x, g x = x)
    {σ : Link C.pt} (hσ : ∀ A : GammaP C.pt, A • σ = σ) : (C.chartFiber σ).ncard = k := by
  have hsurj : Function.Surjective D :=
    Set.range_eq_univ.1 (h.range_eq_univ (k := 2 * (k : ℤ)) (by omega) hg rfl)
  obtain ⟨hE, -, hDm, hd, hDf⟩ := h
  obtain ⟨x₀, hx₀⟩ := hg
  obtain ⟨s₀, hs₀⟩ := hsurj x₀
  have hD1 : D (s₀ + 1) = x₀ + 2 * k := by
    rw [hDf, GTilde.coe_mul_apply, hs₀, hx₀, GTilde.delta_zpow_apply]
    push_cast; ring
  obtain ⟨y₀, hy₀⟩ := linkCover_surjective C.pt θ σ
  have hkey : ∀ s, E s ∈ C.chartFiber σ ↔ ∃ n : ℤ, D s = y₀ + 2 * n := fun s => by
    have e := Set.ext_iff.1 (hd.preimage_chartFiber hσ) s
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply] at e
    rw [← e, ← hy₀, eq_comm, linkCover_eq_linkCover_iff]
  have hI : ∀ s, (x₀ ≤ D s ∧ D s < x₀ + 2 * k) ↔ (s₀ ≤ s ∧ s < s₀ + 1) := fun s => by
    rw [← hD1, ← hs₀, hDm.le_iff_le, hDm.lt_iff_lt]
  set Dinv := Function.surjInv hsurj
  have hDinv : ∀ u, D (Dinv u) = u := Function.surjInv_eq hsurj
  rw [← ncard_int_two_mul_mem_Ico x₀ y₀ k]
  symm
  refine Set.ncard_congr (fun n _ => E (Dinv (y₀ + 2 * n))) (fun n _ => (hkey _).2 ⟨n, hDinv _⟩)
    ?_ ?_
  · intro a b ha hb heq
    have ha' := (hI (Dinv (y₀ + 2 * a))).1 (by rw [hDinv]; exact ha)
    have hb' := (hI (Dinv (y₀ + 2 * b))).1 (by rw [hDinv]; exact hb)
    obtain ⟨m, hm⟩ := hE.fiber _ _ heq
    have hm1 : (m : ℝ) < 1 := by linarith
    have hm2 : (-1 : ℝ) < m := by linarith
    have hm0 : m = 0 := by
      have : m < 1 := by exact_mod_cast hm1
      have : -1 < m := by exact_mod_cast hm2
      omega
    rw [hm0, Int.cast_zero, add_zero] at hm
    have := congrArg D hm
    rw [hDinv, hDinv] at this
    exact_mod_cast (by linarith : (b : ℝ) = a).symm
  · intro x hx
    obtain ⟨s, rfl⟩ := hE.surjective x
    set s' := s + (⌈s₀ - s⌉ : ℤ)
    have hEs : E s' = E s := hE.add_int s _
    have hs'1 : s₀ ≤ s' := by have := Int.le_ceil (s₀ - s); simp only [s']; linarith
    have hs'2 : s' < s₀ + 1 := by have := Int.ceil_lt_add_one (s₀ - s); simp only [s']; linarith
    obtain ⟨n, hn⟩ := (hkey s').1 (by rw [hEs]; exact hx)
    have hnS := (hI s').2 ⟨hs'1, hs'2⟩
    rw [hn] at hnS
    refine ⟨n, hnS, ?_⟩
    have : Dinv (y₀ + 2 * n) = s' := hDm.injective (by rw [hDinv, hn])
    rw [this, hEs]

/-- **`k` future points** of label `ε`. -/
theorem GammaLinkCircle.IsLiftedDev.ncard_isoL_future
    (h : C.IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g)) (hk : 1 ≤ k) (hg : ∃ x, g x = x)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    (C.chartFiber (dirOf C.pt (isoDir ε (C.pt : Causal.Minkowski 2)))).ncard = k :=
  h.ncard_chartFiber hk hg (smul_eq_of_mem_isoLinkDirs hε hp (Or.inl rfl))

/-- **`k` past points** of label `ε`. -/
theorem GammaLinkCircle.IsLiftedDev.ncard_isoL_past
    (h : C.IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g)) (hk : 1 ≤ k) (hg : ∃ x, g x = x)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    (C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : Causal.Minkowski 2)))).ncard = k :=
  h.ncard_chartFiber hk hg (smul_eq_of_mem_isoLinkDirs hε hp (Or.inr rfl))

/-- **`2k` isotropic points of each label** in degree `2k`. -/
theorem GammaLinkCircle.IsLiftedDev.ncard_isoL
    (h : C.IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g)) (hk : 1 ≤ k) (hg : ∃ x, g x = x)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) : (C.isoL ε).ncard = 2 * k := by
  have h1 := h.ncard_isoL_future hk hg hp hε
  have h2 := h.ncard_isoL_past hk hg hp hε
  rw [C.isoL_eq_union, Set.ncard_union_eq _ (Set.finite_of_ncard_pos (by omega))
    (Set.finite_of_ncard_pos (by omega)), h1, h2]
  · ring
  · exact Set.disjoint_left.2 fun x h1 h2 => dirOf_isoDir_ne_neg hε hp (h1.symm.trans h2)

/-- **Degree `2`: one future and one past point** of each label, and no other. -/
theorem GammaLinkCircle.IsLiftedDev.existsUnique_isoL_of_degree_two
    (h : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g)) (hg : ∃ x, g x = x)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) :
    (∃! x : L, @chartAt (Link C.pt) _ L _ C.atlas x x =
        dirOf C.pt (isoDir ε (C.pt : Causal.Minkowski 2))) ∧
      (∃! x : L, @chartAt (Link C.pt) _ L _ C.atlas x x =
        dirOf C.pt (-isoDir ε (C.pt : Causal.Minkowski 2))) ∧
      (C.isoL ε).ncard = 2 := by
  have h' : C.IsLiftedDev θ E D (GTilde.delta ^ (2 * ((1 : ℕ) : ℤ)) * g) := by
    rw [Nat.cast_one, mul_one]; exact h
  have hu : ∀ {S : Set L}, S.ncard = 1 → ∃! x, x ∈ S := fun hS => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hS
    exact ⟨a, by rw [ha]; rfl, fun y hy => by rw [ha] at hy; exact hy⟩
  exact ⟨hu (h'.ncard_isoL_future le_rfl hg hp hε), hu (h'.ncard_isoL_past le_rfl hg hp hε),
    h'.ncard_isoL le_rfl hg hp hε⟩

end Count

/-! ### Instances -/

section Instances

/-- **Degree `2`, both signs**: at every `p ∈ dS²` a positive and a negative space-like link of
degree `2` have exactly two `ε`-isotropic points, for both labels. -/
theorem exists_isoL_ncard_two {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
        C.IsSpacelikePositive ∧ (C.isoL 1).ncard = 2 ∧ (C.isoL (-1)).ncard = 2) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
        C.IsSpacelikeNegative ∧ (C.isoL 1).ncard = 2 ∧ (C.isoL (-1)).ncard = 2) := by
  obtain ⟨⟨L, tL, C, θ, E, D, g, hpt, -, hC, hfix, -, hpos⟩,
    ⟨L', tL', C', θ', E', D', g', hpt', -, hC', hfix', -, hneg⟩⟩ :=
    exists_spacelike_degree_two_mul hp (k := 1) le_rfl
  have hp1 : C.pt ∈ HS.piece 2 .deSitter := hpt ▸ hp
  have hp2 : C'.pt ∈ HS.piece 2 .deSitter := hpt' ▸ hp
  exact ⟨⟨L, tL, C, hpt, hpos, hC.ncard_isoL le_rfl hfix hp1 (one_pow 2),
      hC.ncard_isoL le_rfl hfix hp1 neg_one_sq⟩,
    ⟨L', tL', C', hpt', hneg, hC'.ncard_isoL le_rfl hfix' hp2 (one_pow 2),
      hC'.ncard_isoL le_rfl hfix' hp2 neg_one_sq⟩⟩

/-- **Degree `4`**: four `ε`-isotropic points. -/
theorem exists_isoL_ncard_four {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.IsSpacelikePositive ∧ (C.isoL 1).ncard = 4 ∧ (C.isoL (-1)).ncard = 4 := by
  obtain ⟨⟨L, tL, C, θ, E, D, g, hpt, -, hC, hfix, -, hpos⟩, -⟩ :=
    exists_spacelike_degree_two_mul hp (k := 2) (by norm_num)
  have hp1 : C.pt ∈ HS.piece 2 .deSitter := hpt ▸ hp
  exact ⟨L, tL, C, hpt, hpos, hC.ncard_isoL (by norm_num) hfix hp1 (one_pow 2),
    hC.ncard_isoL (by norm_num) hfix hp1 neg_one_sq⟩

/-- **The regular link**, as the `1`-fold cover of `ℓ(p)` from `GX.exists_kfold_cover_regular`:
two `ε`-isotropic points. -/
theorem exists_isoL_ncard_regular {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter)
    (θ : TpHS p ≃ₗ[ℝ] ℂ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L) (E : ℝ → L)
      (D : ℝ → ℝ), (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ)) ∧
        ((GammaLinkCircle.mk p cs hcs hL).isoL 1).ncard = 2 ∧
        ((GammaLinkCircle.mk p cs hcs hL).isoL (-1)).ncard = 2 := by
  obtain ⟨L, tL, cs, hcs, hL, E, D, -, hC, -⟩ := exists_kfold_cover_regular p θ (k := 1) le_rfl
  have hC' : (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D
      (GTilde.delta ^ (2 * ((1 : ℕ) : ℤ)) * 1) := by rw [mul_one]; exact hC
  have hfix : ∃ x, (1 : GTilde) x = x := ⟨0, GTilde.one_apply 0⟩
  refine ⟨L, tL, cs, hcs, hL, E, D, ?_, hC'.ncard_isoL le_rfl hfix hp (one_pow 2),
    hC'.ncard_isoL le_rfl hfix hp neg_one_sq⟩
  rw [Nat.cast_one, mul_one] at hC
  exact hC

end Instances

end GX
