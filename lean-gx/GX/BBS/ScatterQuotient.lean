import GX.BBS.ScatterSubmersion

/-!
# The systems of `N` turns whose product is `1`, modulo the isometries, form a topological manifold of dimension `2N − 6`

Research target `T-gx-scatter-quotient` (`roadmap/roadmap.toml`), for Chapter 8 of `lectures/particles`.
Source: `lectures/particles/audit/dossier-5-scattering.md`, § 3, step 1. No ledger label is claimed. 0 `sorry`.

> `G` acts on it freely […] and properly […]. So the quotient is a Hausdorff manifold of dimension `2N − 6`.

`Sys α` is the space of the systems `p = (p₁, …, p_N)` of points of `ℍ²`, not all equal, for which the product of the
turns of angles `α_i` around the `p_i` is `1`. `Momenta α` is its quotient by `SO₀(1,2)`, with the quotient topology.

* `nf i j p`, the normal form: the image of `p` in the slice `Slice i j`, **given by a formula** in the products
  `⟨p_i | p_k⟩`, `⟨p_j | p_k⟩` and the determinants `det (p_i, p_j, p_k)`. So it does not change under `SO₀(1,2)`
  (`nf_lorentz`), it is the identity on the slice (`nf_of_mem`), and it is continuous (`continuousOn_nf`).
* `mod_t2`: `Momenta α` is Hausdorff. `isOpenQuotientMap_mk`: `Sys α → Momenta α` is open.
* `mod_chart`, **the theorem**: every point of `Momenta α` is in the source of a homeomorphism from an open set of `Momenta α` to an
  open set of a vector space of dimension `2N − 6`. `mod_secondCountable`.

## Hypothesis checklist

| dossier | here |
|---|---|
| angles not `0` modulo `2π` | ✓ `cos α_i ≠ 1`, in `mod_chart` only |
| the `p_i` not all equal | ✓ in `Sys` |
| « Hausdorff manifold of dimension `2N − 6` » | ⚠ topological manifold: Hausdorff, countable basis, charts. That the charts are smooth is not stated |

## SCOPE (disclosed)

* **(a)** The space of the momenta only. The step to the spheres with singularities is § 3, step 2, of the dossier.
* **(b)** `Momenta α` may be empty: then there is no chart to give. For `N ≤ 2` and angles not in `2πℤ` it is empty, by `mod_chart`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Real Filter Topology

namespace GX.Scatter

local notation "𝕄" => Causal.Minkowski 2
local notation "𝔼" => (Causal.Minkowski 2 →L[ℝ] Causal.Minkowski 2)

open Causal.Flat (minkB)

variable {N : ℕ}

/-! ### The normal form -/

/-- **The normal form** of a system with `p_i ≠ p_j`: its image in the slice, by a formula. -/
def nf (i j : Fin N) (p : Fin N → 𝕄) : Fin N → 𝕄 := fun k =>
  mink3 (-minkB (p i) (p k))
    ((minkB (p j) (p k) + minkB (p i) (p j) * minkB (p i) (p k)) / √(minkB (p i) (p j) ^ 2 - 1))
    (vol3 (p i) (p j) (p k) / √(minkB (p i) (p j) ^ 2 - 1))

theorem nf_lorentz (i j : Fin N) (p : Fin N → 𝕄) (g : Causal.Flat.lorentz 2) :
    nf i j (fun k => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p k)) = nf i j p := by
  funext k
  simp only [nf, minkB_lorentz, vol3_lorentz]

theorem nf_of_mem {i j : Fin N} {q : Fin N → 𝕄} (hq : q ∈ Slice i j) : nf i j q = q := by
  obtain ⟨hH, hi, h1, h0⟩ := hq
  have hb : ∀ x : 𝕄, minkB base x = -x.1 := fun x => by rw [base, timeUnit_eq, minkB_coords]; simp
  have hj := (hH j).1
  rw [minkQ_coords, h1] at hj
  have hs : √(minkB (q i) (q j) ^ 2 - 1) = (q j).2 0 := by
    rw [hi, hb, show (-(q j).1) ^ 2 - 1 = (q j).2 0 ^ 2 by linarith, Real.sqrt_sq h0.le]
  funext k
  rw [nf, hs, hi, hb, hb]
  apply mink3_ext
  · simp
  · rw [mink3_snd_zero, div_eq_iff h0.ne', minkB_coords, h1]; ring
  · rw [mink3_snd_one, div_eq_iff h0.ne', vol3_eq, base, timeUnit_eq, h1]; simp; ring

/-- The normal form is the image of the system by an isometry, and it is in the slice. -/
theorem exists_nf {p : Fin N → 𝕄} (hp : ∀ k, p k ∈ Hyp) {i j : Fin N} (hij : p i ≠ p j) :
    ∃ g : Causal.Flat.lorentz 2, nf i j p = (fun k => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p k)) ∧ nf i j p ∈ Slice i j := by
  obtain ⟨g, hg, -⟩ := existsUnique_slice hp hij
  have h := nf_of_mem hg
  rw [nf_lorentz] at h
  exact ⟨g, h, h ▸ hg⟩

theorem one_lt_minkB_sq {p q : 𝕄} (hp : p ∈ Hyp) (hq : q ∈ Hyp) (h : p ≠ q) : 1 < minkB p q ^ 2 := by
  have h1 := exists_nf (N := 2) (p := ![p, q]) (i := 0) (j := 1)
    (fun k => by fin_cases k <;> assumption) h
  obtain ⟨g, hg, hH, hi, h2, h0⟩ := h1
  rw [hg] at hH hi h2 h0
  have e : minkB p q = -((g : 𝕄 ≃ₗ[ℝ] 𝕄) q).1 := by
    rw [← minkB_lorentz g p q, show (g : 𝕄 ≃ₗ[ℝ] 𝕄) p = base from hi, base, timeUnit_eq, minkB_coords]; simp
  have h3 : Causal.Flat.minkQ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) q) = -1 := (hH 1).1
  have h2' : ((g : 𝕄 ≃ₗ[ℝ] 𝕄) q).2 1 = 0 := h2
  have h0' : 0 < ((g : 𝕄 ≃ₗ[ℝ] 𝕄) q).2 0 := h0
  rw [minkQ_coords, h2'] at h3
  rw [e]; nlinarith

theorem continuous_coord (k : Fin N) : (Continuous fun p : Fin N → 𝕄 => (p k).1) ∧
    (Continuous fun p : Fin N → 𝕄 => (p k).2 0) ∧ Continuous fun p : Fin N → 𝕄 => (p k).2 1 :=
  ⟨by fun_prop, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_snd.comp (continuous_apply k)),
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_snd.comp (continuous_apply k))⟩

theorem continuous_minkB_apply (i k : Fin N) : Continuous fun p : Fin N → 𝕄 => minkB (p i) (p k) := by
  obtain ⟨a0, a1, a2⟩ := continuous_coord (N := N) i
  obtain ⟨b0, b1, b2⟩ := continuous_coord (N := N) k
  simp only [minkB_coords]
  exact (((a0.mul b0).neg.add (a1.mul b1)).add (a2.mul b2))

theorem continuous_mink3 : Continuous fun z : ℝ × ℝ × ℝ => mink3 z.1 z.2.1 z.2.2 := by
  unfold mink3
  refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

/-- The normal form is continuous where `p_i ≠ p_j`. -/
theorem continuousOn_nf (i j : Fin N) :
    ContinuousOn (nf i j) {p : Fin N → 𝕄 | (∀ k, p k ∈ Hyp) ∧ p i ≠ p j} := by
  have hs : ContinuousOn (fun p : Fin N → 𝕄 => √(minkB (p i) (p j) ^ 2 - 1))
      {p : Fin N → 𝕄 | (∀ k, p k ∈ Hyp) ∧ p i ≠ p j} :=
    (Real.continuous_sqrt.comp (((continuous_minkB_apply i j).pow 2).sub continuous_const)).continuousOn
  have h0 : ∀ p ∈ {p : Fin N → 𝕄 | (∀ k, p k ∈ Hyp) ∧ p i ≠ p j}, √(minkB (p i) (p j) ^ 2 - 1) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.2 (by linarith [one_lt_minkB_sq (hp.1 i) (hp.1 j) hp.2])).ne'
  have hv : ∀ k, Continuous fun p : Fin N → 𝕄 => vol3 (p i) (p j) (p k) := fun k => by
    obtain ⟨a0, a1, a2⟩ := continuous_coord (N := N) i
    obtain ⟨b0, b1, b2⟩ := continuous_coord (N := N) j
    obtain ⟨c0, c1, c2⟩ := continuous_coord (N := N) k
    simp only [vol3_eq]
    fun_prop
  refine continuousOn_pi.2 fun k => ?_
  exact continuous_mink3.comp_continuousOn ((continuous_minkB_apply i k).neg.continuousOn.prodMk
    ((((continuous_minkB_apply j k).add ((continuous_minkB_apply i j).mul
      (continuous_minkB_apply i k))).continuousOn.div hs h0).prodMk ((hv k).continuousOn.div hs h0)))

/-! ### The quotient -/

/-- The product is `1` for the image of a system if it is for the system. -/
theorem turnProd_lorentz {α : Fin N → ℝ} {p : Fin N → 𝕄} (g : Causal.Flat.lorentz 2) (h : turnProd α p = 1) :
    turnProd α (fun k => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p k)) = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (g : 𝕄 ≃ₗ[ℝ] 𝕄).surjective v
  have h1 : mu (fun i => Real.sin (α i)) (fun i => 1 - Real.cos (α i)) p = 1 := h
  rw [turnProd, mu_lorentz, h1]; rfl

/-- **The systems** of points of `ℍ²`, not all equal, whose product of turns is `1`. -/
def Sys (α : Fin N → ℝ) : Type :=
  {p : Fin N → 𝕄 // (∀ k, p k ∈ Hyp) ∧ (∃ i j, p i ≠ p j) ∧ turnProd α p = 1}

instance (α : Fin N → ℝ) : TopologicalSpace (Sys α) := instTopologicalSpaceSubtype

variable {α : Fin N → ℝ}

/-- The action of an isometry on a system. -/
def act (g : Causal.Flat.lorentz 2) (p : Sys α) : Sys α :=
  ⟨fun k => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (p.1 k), fun k => lorentz_mem_hyp g (p.2.1 k), by
    obtain ⟨i, j, h⟩ := p.2.2.1
    exact ⟨i, j, fun e => h ((g : 𝕄 ≃ₗ[ℝ] 𝕄).injective e)⟩, turnProd_lorentz g p.2.2.2⟩

theorem act_inv_act (g : Causal.Flat.lorentz 2) (p : Sys α) : act g⁻¹ (act g p) = p :=
  Subtype.ext (funext fun _ => LinearEquiv.symm_apply_apply _ _)

theorem act_act (g h : Causal.Flat.lorentz 2) (p : Sys α) : act g (act h p) = act (g * h) p := rfl

/-- Two systems are equivalent if an element of `SO₀(1,2)` sends one to the other. -/
def sysSetoid (α : Fin N → ℝ) : Setoid (Sys α) where
  r p q := ∃ g, act g p = q
  iseqv := ⟨fun _ => ⟨1, rfl⟩, fun {p q} ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, act_inv_act]⟩,
    fun {p q r} ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [← act_act, h, h']⟩⟩

/-- **The space of the momenta**: the systems modulo `SO₀(1,2)`. -/
def Momenta (α : Fin N → ℝ) : Type := Quotient (sysSetoid α)

instance (α : Fin N → ℝ) : TopologicalSpace (Momenta α) := instTopologicalSpaceQuotient

/-- The class of a system. -/
def Momenta.mk (p : Sys α) : Momenta α := Quotient.mk (sysSetoid α) p

theorem Momenta.mk_eq_iff {p q : Sys α} : Momenta.mk p = Momenta.mk q ↔ ∃ g, act g p = q := Quotient.eq (r := sysSetoid α)

theorem continuous_act (g : Causal.Flat.lorentz 2) : Continuous (act g : Sys α → Sys α) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  exact (LinearMap.continuous_of_finiteDimensional ((g : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp
    ((continuous_apply k).comp continuous_subtype_val)

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (Momenta.mk : Sys α → Momenta α) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  have e : Momenta.mk ⁻¹' (Momenta.mk '' U) = ⋃ g : Causal.Flat.lorentz 2, act g ⁻¹' U := by
    ext p
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨g, hg⟩ := Momenta.mk_eq_iff.1 h.symm
      exact ⟨g, hg ▸ hq⟩
    · rintro ⟨g, hg⟩
      exact ⟨_, hg, (Momenta.mk_eq_iff.2 ⟨g, rfl⟩).symm⟩
  show IsOpen (Momenta.mk ⁻¹' (Momenta.mk '' U))
  rw [e]
  exact isOpen_iUnion fun g => hU.preimage (continuous_act g)

/-- **`Momenta α` is Hausdorff**: the action is proper. -/
theorem mod_t2 : T2Space (Momenta α) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk]
  haveI : FirstCountableTopology (Sys α) := by unfold Sys; infer_instance
  refine IsSeqClosed.isClosed fun z w hz hw => ?_
  choose g hg using fun n => Momenta.mk_eq_iff.1 (hz n)
  have h1 : Tendsto (fun n => (z n).1.1) atTop (𝓝 w.1.1) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hw
  have h2 : Tendsto (fun n => (z n).2.1) atTop (𝓝 w.2.1) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hw
  obtain ⟨i, -⟩ := w.1.2.2.1
  let X : ℕ → 𝔼 := fun n => LinearMap.toContinuousLinearMap ((g n : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)
  have hX : ∀ n, X n ∈ LorSet := fun n => ⟨g n, fun _ => rfl⟩
  have hXz : ∀ n k, X n ((z n).1.1 k) = (z n).2.1 k := fun n k => congrFun (congrArg Subtype.val (hg n)) k
  have hc : Continuous fun p : Fin N → 𝕄 => (p i).1 := (continuous_coord i).1
  obtain ⟨C₁, hC₁⟩ := ((hc.tendsto _).comp h1).bddAbove_range
  obtain ⟨C₂, hC₂⟩ := ((hc.tendsto _).comp h2).bddAbove_range
  have hb : ∀ n, X n ∈ Metric.closedBall (0 : 𝔼) (6 * max C₁ C₂ ^ 2) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine norm_le_of_move (hX n) ((z n).1.2.1 i) ((hC₁ ⟨n, rfl⟩).trans (le_max_left _ _)) ?_
    rw [hXz]
    exact (hC₂ ⟨n, rfl⟩).trans (le_max_right _ _)
  obtain ⟨Y, -, φ, hφ, hY⟩ := (ProperSpace.isCompact_closedBall (0 : 𝔼) _).tendsto_subseq hb
  obtain ⟨h, hh⟩ := isClosed_lorSet.mem_of_tendsto hY (Eventually.of_forall fun n => hX (φ n))
  refine Momenta.mk_eq_iff.2 ⟨h, Subtype.ext (funext fun k => ?_)⟩
  show (h : 𝕄 ≃ₗ[ℝ] 𝕄) (w.1.1 k) = w.2.1 k
  rw [← hh]
  have h3 : Tendsto (fun n => X (φ n) ((z (φ n)).1.1 k)) atTop (𝓝 (Y (w.1.1 k))) := by
    have hev : Continuous fun y : 𝔼 × 𝕄 => y.1 y.2 := by fun_prop
    exact (hev.tendsto (Y, w.1.1 k)).comp (hY.prodMk_nhds
      ((((continuous_apply k).tendsto _).comp h1).comp hφ.tendsto_atTop))
  have h4 : Tendsto (fun n => X (φ n) ((z (φ n)).1.1 k)) atTop (𝓝 (w.2.1 k)) := by
    simp only [hXz]
    exact (((continuous_apply k).tendsto _).comp h2).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique h3 h4

theorem mod_secondCountable : SecondCountableTopology (Momenta α) := by
  haveI : SecondCountableTopology (Sys α) := by unfold Sys; infer_instance
  exact isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology isOpenQuotientMap_mk.isOpenMap

/-- **The space of the momenta is a topological manifold of dimension `2N − 6`**: near each of its points it is
homeomorphic to an open set of a vector space of this dimension. With `mod_t2` and `mod_secondCountable`. -/
theorem mod_chart (hα : ∀ i, Real.cos (α i) ≠ 1) (x : Momenta α) :
    ∃ K : Submodule ℝ (Fin N → 𝕄), Module.finrank ℝ K + 6 = 2 * N ∧
      ∃ e : OpenPartialHomeomorph (Momenta α) K, x ∈ e.source := by
  obtain ⟨p, rfl⟩ : ∃ p, Momenta.mk p = x := Quotient.mk_surjective x
  obtain ⟨i, j, hij⟩ := p.2.2.1
  have hnf : ∀ q : Sys α, q.1 i ≠ q.1 j → nf i j q.1 ∈ Slice i j ∧ turnProd α (nf i j q.1) = 1 := fun q hq => by
    obtain ⟨g, hg, hs⟩ := exists_nf q.2.1 hq
    exact ⟨hs, by rw [hg]; exact turnProd_lorentz g q.2.2.2⟩
  obtain ⟨K, hK, E, hE, hEs⟩ := slice_chart hα (hnf p hij).1 (hnf p hij).2
  refine ⟨K, hK, ?_⟩
  set c := (E (nf i j p.1)).1 with hc
  -- a point of the slice is a system
  have hsys : ∀ q, q ∈ Slice i j → turnProd α q = 1 → (∀ k, q k ∈ Hyp) ∧ (∃ i j, q i ≠ q j) ∧ turnProd α q = 1 :=
    fun q hq h1 => ⟨hq.1, ⟨i, j, fun h => by
      have := hq.2.2.2
      rw [← h, hq.2.1, base, timeUnit_eq, mink3_snd_zero] at this
      exact lt_irrefl _ this⟩, h1⟩
  have hinv : ∀ k : K, (c, k) ∈ E.target → E.symm (c, k) ∈ Slice i j ∧ turnProd α (E.symm (c, k)) = 1 :=
    fun k hk => (hEs _ (E.map_target hk)).1 (by rw [E.right_inv hk])
  classical
  let f : Momenta α → K := Quotient.lift (fun q : Sys α => (E (nf i j q.1)).2) (by
    rintro a b ⟨g, rfl⟩
    show (E (nf i j a.1)).2 = (E (nf i j (fun k => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.1 k)))).2
    rw [nf_lorentz])
  have hf : ∀ q : Sys α, f (Momenta.mk q) = (E (nf i j q.1)).2 := fun _ => rfl
  let g : K → Momenta α := fun k => if h : (c, k) ∈ E.target then
    Momenta.mk ⟨E.symm (c, k), hsys _ (hinv k h).1 (hinv k h).2⟩ else Momenta.mk p
  have hg : ∀ k (h : (c, k) ∈ E.target), g k = Momenta.mk ⟨E.symm (c, k), hsys _ (hinv k h).1 (hinv k h).2⟩ :=
    fun k h => dif_pos h
  let S : Set (Sys α) := {q | q.1 i ≠ q.1 j ∧ nf i j q.1 ∈ E.source}
  have hcn : ContinuousOn (fun q : Sys α => nf i j q.1) {q | q.1 i ≠ q.1 j} :=
    (continuousOn_nf i j).comp continuous_subtype_val.continuousOn fun q hq => ⟨q.2.1, hq⟩
  have hne : IsOpen {q : Sys α | q.1 i ≠ q.1 j} :=
    isOpen_ne_fun ((continuous_apply i).comp (continuous_subtype_val (p := fun p : Fin N → 𝕄 => _)))
      ((continuous_apply j).comp (continuous_subtype_val (p := fun p : Fin N → 𝕄 => _)))
  have hS : IsOpen S := hcn.isOpen_inter_preimage hne E.open_source
  have hSg : ∀ q a, act a q ∈ S ↔ q ∈ S := fun q a => by
    show (_ ≠ _ ∧ nf i j (fun k => (a : 𝕄 ≃ₗ[ℝ] 𝕄) (q.1 k)) ∈ E.source) ↔ _
    rw [nf_lorentz]
    exact and_congr_left fun _ => (a : 𝕄 ≃ₗ[ℝ] 𝕄).injective.ne_iff
  have hpre : Momenta.mk ⁻¹' (Momenta.mk '' S) = S := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro q ⟨q', hq', h⟩
    obtain ⟨a, rfl⟩ := Momenta.mk_eq_iff.1 h
    exact (hSg _ _).2 hq'
  have hU : IsOpen (Momenta.mk '' S) := isOpenQuotientMap_mk.isOpenMap _ hS
  have hT : IsOpen {k : K | (c, k) ∈ E.target} := E.open_target.preimage (by fun_prop)
  have hval : ∀ q ∈ S, E (nf i j q.1) = (c, f (Momenta.mk q)) := fun q hq =>
    Prod.ext ((hEs _ hq.2).2 (hnf q hq.1)) rfl
  refine ⟨⟨⟨f, g, Momenta.mk '' S, {k | (c, k) ∈ E.target}, ?_, ?_, ?_, ?_⟩, hU, hT, ?_, ?_⟩, ⟨p, ⟨hij, hE⟩, rfl⟩⟩
  · rintro _ ⟨q, hq, rfl⟩
    show (c, f (Momenta.mk q)) ∈ E.target
    rw [← hval q hq]; exact E.map_source hq.2
  · intro k hk
    rw [hg k hk]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨-, hi, -, h0⟩ := (hinv k hk).1
      intro h
      change E.symm (c, k) i = E.symm (c, k) j at h
      rw [← h, hi, base, timeUnit_eq, mink3_snd_zero] at h0
      exact lt_irrefl _ h0
    · show nf i j (E.symm (c, k)) ∈ E.source
      rw [nf_of_mem (hinv k hk).1]; exact E.map_target hk
  · rintro _ ⟨q, hq, rfl⟩
    have ht : (c, f (Momenta.mk q)) ∈ E.target := by rw [← hval q hq]; exact E.map_source hq.2
    rw [hg _ ht]
    obtain ⟨a, ha, -⟩ := exists_nf q.2.1 hq.1
    refine (Momenta.mk_eq_iff.2 ⟨a, Subtype.ext ?_⟩).symm
    show (fun k => (a : 𝕄 ≃ₗ[ℝ] 𝕄) (q.1 k)) = E.symm (c, f (Momenta.mk q))
    rw [← hval q hq, E.left_inv hq.2, ha]
  · intro k hk
    rw [hg k hk, hf]
    show (E (nf i j (E.symm (c, k)))).2 = k
    rw [nf_of_mem (hinv k hk).1, E.right_inv hk]
  · rw [isOpenQuotientMap_mk.isQuotientMap.continuousOn_isOpen_iff hU, hpre]
    exact continuous_snd.comp_continuousOn (E.continuousOn.comp (hcn.mono fun q hq => hq.1) fun q hq => hq.2)
  · rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun k : {k : K | (c, k) ∈ E.target} => E.symm (c, (k : K)) :=
      E.continuousOn_symm.comp_continuous (by fun_prop) fun k => k.2
    have h2 : Continuous fun k : {k : K | (c, k) ∈ E.target} =>
        (⟨E.symm (c, (k : K)), hsys _ (hinv k.1 k.2).1 (hinv k.1 k.2).2⟩ : Sys α) := h1.subtype_mk _
    refine (isOpenQuotientMap_mk.continuous.comp h2).congr fun k => ?_
    exact (hg k.1 k.2).symm

/-- **Two into two**: the space of the momenta is not empty, and it is a surface. -/
theorem two_into_two_mod {θ₁ θ₂ : ℝ} (h1 : Real.cos θ₁ ≠ 1) (h2 : Real.cos θ₂ ≠ 1) :
    Nonempty (Momenta ![θ₁, θ₂, -θ₂, -θ₁]) ∧ ∀ x : Momenta ![θ₁, θ₂, -θ₂, -θ₁], ∃ K : Submodule ℝ (Fin 4 → 𝕄),
      Module.finrank ℝ K = 2 ∧ ∃ e : OpenPartialHomeomorph (Momenta ![θ₁, θ₂, -θ₂, -θ₁]) K, x ∈ e.source := by
  obtain ⟨hH, hα, hne, -, hp, -⟩ := two_into_two h1 h2 one_pos
  refine ⟨⟨Momenta.mk ⟨_, hH, ⟨0, 1, hne⟩, hp⟩⟩, fun x => ?_⟩
  obtain ⟨K, hK, e⟩ := mod_chart hα x
  exact ⟨K, by omega, e⟩

end GX.Scatter
