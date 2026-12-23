import Lorentz.BornInfeldGHDs.Theorems

/-!
# Larger regions of the plane `(ρ, σ)`, and an infinite family of them

Programme target T-loc-born-infeld-mghds (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.** The regions for the remark on maximal
developments after Theorem 3.45 of Eperon–Reall–Sbierski 1802.03020, `ghd_02_19.tex:731–733`, which the paper leaves to the reader.

Notation of `Lorentz.BornInfeldGHDs.Regions`: `c = (ρ_c, σ_c)` is the point of contact, `η_min = η(c)`, `F(ρ; η) = xiAlong φ η ρ`.

* `regionACut`: the points of `V_a` with `σ < τ` or `ρ > ρ₀`. `regionBCut`: those of `V_b` with `η < η_min + δ`. Both are past sets.
* `IsBump.isGHDRegion_union`: a past set in `V_a` and one in `V_b` have a union on which `Ψ` is injective, when no point of the first with `ρ ≤ ρ₀` and no point of the second have the
  same image.
* `IsBump.exists_sep_left`, `exists_sep_right`: **this holds near the level `η_min`, off the point of contact.** On the level set of `η_min` the function `F(·; η_min)` is strictly increasing. If
  `σ < τ < σ_c` on the left, then `ρ ≤ ρ_c - κ`, and `F` is smaller there than at `ρ_c` by a fixed amount. `F` is nonincreasing in `η`, with a bounded slope, so the inequality
  remains for `η < η_min + δ`. The same with `ρ > r` on the right.
* `IsBump.exists_larger_regionA`, `exists_larger_regionB`: regions strictly larger than `V_a` and `V_b`.
* `IsBump.exists_family`: **an infinite family of regions** `V_n = regionACut τ_n ∪ regionBCut δ_n`, `τ_n` increasing below `σ_c`. For `n < m` some `x` has a preimage in `V_m`, on the left, and
  another in `V_n`, on the right: a crossing at a level below `η_min + δ_n` (`IsBump.exists_crossing_lt`, `Lorentz.BornInfeldGHDs.Regions`), `τ_{n+1}` being chosen above the `σ` of its left point.

## SCOPE (disclosed)

* For any profile with the properties `IsBump`, not for the Gaussian only. That the solutions differ at a crossing needs `φ` increasing (`hodographSolution_ne`) and is in `Theorems`.
* The regions are not maximal, and no maximal region is described.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

variable {φ : ℝ → ℝ} {r T : ℝ}

/-- The points of `V_a` with `σ < τ` or `ρ > ρ₀`. -/
def regionACut (φ : ℝ → ℝ) (r : ℝ) (c : ℝ × ℝ) (ρ₀ τ : ℝ) : Set (ℝ × ℝ) := regionA φ r c ρ₀ ∩ ({p | p.2 < τ} ∪ {p | ρ₀ < p.1})

/-- The points of `V_b` with `η < η_min + δ`. -/
def regionBCut (φ : ℝ → ℝ) (r : ℝ) (c : ℝ × ℝ) (δ : ℝ) : Set (ℝ × ℝ) := regionB φ r c ∩ {p | eta φ p < eta φ c + δ}

theorem IsPastRegion.inter {V W : Opens (ℝ × ℝ)} (hV : IsPastRegion V) (hW : IsPastRegion W) : IsPastRegion (V ⊓ W) :=
  fun p hp q h1 h2 ↦ ⟨hV p hp.1 q h1 h2, hW p hp.2 q h1 h2⟩

theorem IsPastRegion.union {V W : Opens (ℝ × ℝ)} (hV : IsPastRegion V) (hW : IsPastRegion W) : IsPastRegion (V ⊔ W) := fun p hp q h1 h2 ↦
  hp.imp (fun h ↦ hV p h q h1 h2) fun h ↦ hW p h q h1 h2

namespace IsBump

variable (h : IsBump φ r)
include h

/-! ### `F` near the level `η_min` -/

/-- `φ'²` is bounded. -/
theorem exists_bound : ∃ M : ℝ, 0 < M ∧ ∀ x, deriv φ x ^ 2 ≤ M := by
  have hc : Continuous fun x ↦ deriv φ x ^ 2 := h.profile.contDiff_deriv₁.continuous.pow 2
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -r) (b := r)).bddAbove_image hc.continuousOn
  have h0 := h.deriv_pos 0 (by simpa using h.pos)
  refine ⟨max B (1 / deriv φ 0 ^ 2), lt_max_of_lt_right (by positivity), fun x ↦ ?_⟩
  rcases le_or_gt |x| r with hx | hx
  · exact (hB (mem_image_of_mem _ (abs_le.1 hx))).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := h.outside x 0 (by have := sq_lt_sq' (by linarith [h.pos]) hx; rw [sq_abs] at this; simpa using this)
    rw [le_div_iff₀ h0]; exact h1.le

theorem xiAlong_anti {η η' : ℝ} (hη : η ≤ η') (x : ℝ) : xiAlong φ η' x ≤ xiAlong φ η x :=
  sub_le_sub_left (setIntegral_mono_set (h.profile.conv₂ _) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Iic_subset_Iic.2 (sub_le_sub_right hη _)).eventuallyLE) x

theorem sub_le_xiAlong {M : ℝ} (hM : ∀ x, deriv φ x ^ 2 ≤ M) {η η' : ℝ} (hη : η ≤ η') (x : ℝ) : xiAlong φ η x - M * (η' - η) ≤ xiAlong φ η' x := by
  have h1 := image_sub_le_mul_sub_of_deriv_le (f := fun s ↦ ∫ x in Iic s, deriv φ x ^ 2) (fun s ↦ (h.profile.hasDerivAt_integral₂ s).differentiableAt)
    (C := M) (fun s ↦ by rw [(h.profile.hasDerivAt_integral₂ s).deriv]; exact hM s) (sub_le_sub_right hη (rightTail φ x))
  simp only [xiAlong]
  simp only [sub_sub_sub_cancel_right] at h1
  linarith

theorem rightTail_sub_le {M : ℝ} (hM : ∀ x, deriv φ x ^ 2 ≤ M) {x y : ℝ} (hxy : x ≤ y) : rightTail φ x - rightTail φ y ≤ M * (y - x) := by
  have hd : ∀ s, HasDerivAt (fun s ↦ -rightTail φ s) (deriv φ s ^ 2) s := fun s ↦ by simpa using (h.hasDerivAt_rightTail s).fun_neg
  linarith [image_sub_le_mul_sub_of_deriv_le (fun s ↦ (hd s).differentiableAt) (C := M) (fun s ↦ by rw [(hd s).deriv]; exact hM s) hxy]

variable {c : ℝ × ℝ} (hc : IsContact φ r c) {ρ₀ : ℝ}
include hc

/-- The level set of `η_min` is outside the circle, but for the point of contact. -/
theorem outside_of_eta_eq {p : ℝ × ℝ} (hp : eta φ p = eta φ c) (hne : p.1 ≠ c.1) : r ^ 2 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra! hn
  obtain ⟨h1, -, -, ha, hm⟩ := h.contact_facts hc
  have hx : p.1 ∈ Icc (-r) r := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2]) h.pos.le)
  have h3 := etaArc_le_eta (φ := φ) hn
  rw [hp, ← h.etaArc_contact hc] at h3
  rcases lt_or_gt_of_ne hne with h4 | h4
  · exact absurd (ha ⟨hx.1, h4.le⟩ ⟨by linarith [h1.1, h.pos], le_rfl⟩ h4) (not_lt.2 h3)
  · exact absurd (hm ⟨le_rfl, h1.2.le⟩ ⟨h4.le, hx.2⟩ h4) (not_lt.2 h3)

/-- `F(·; η_min)` is strictly increasing. -/
theorem strictMono_xiAlong_contact : StrictMono (xiAlong φ (eta φ c)) := by
  have key : ∀ x, x ≠ c.1 → r ^ 2 < x ^ 2 + (eta φ c - rightTail φ x) ^ 2 := fun x hx ↦
    h.outside_of_eta_eq hc (p := (x, eta φ c - rightTail φ x)) (by simp [eta]) hx
  exact (h.strictMonoOn_xiAlong (convex_Iic c.1) fun x hx ↦ key x (by rw [interior_Iic] at hx; exact hx.ne)).Iic_union_Ici
    (h.strictMonoOn_xiAlong (convex_Ici c.1) fun x hx ↦ key x (by rw [interior_Ici] at hx; exact ne_of_gt hx))

/-- On `V_b` a point with `η ≥ η_min` has `ρ > ρ_c`. -/
theorem lt_regionB_fst {q : ℝ × ℝ} (hq : q ∈ regionB φ r c) (hη : eta φ c ≤ eta φ q) : c.1 < q.1 := by
  obtain ⟨hc1, -⟩ := h.contact_facts hc
  rcases hq with (hq | hq) | hq
  · exact absurd hη (not_le.2 hq)
  · exact hc1.2.trans hq
  · exact hq.2

/-- **Separation, `σ < τ < σ_c` on the left.** -/
theorem exists_sep_left {τ : ℝ} (hτ : τ < c.2) : ∃ δ > 0, ∀ p ∈ regionA φ r c ρ₀, p.1 ≤ ρ₀ → p.2 < τ → ∀ q ∈ regionB φ r c, eta φ c ≤ eta φ p →
    eta φ p < eta φ c + δ → hodograph φ φ p ≠ hodograph φ φ q := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  have hκ : 0 < (c.2 - τ) / M := div_pos (sub_pos.2 hτ) hM0
  have hgap := h.strictMono_xiAlong_contact hc (sub_lt_self c.1 hκ)
  refine ⟨(xiAlong φ (eta φ c) c.1 - xiAlong φ (eta φ c) (c.1 - (c.2 - τ) / M)) / M, div_pos (sub_pos.2 hgap) hM0,
    fun p hp hp0 hpτ q hq hη hη' he ↦ ?_⟩
  have e : eta φ p = eta φ q := congrArg Prod.snd he
  have e' : xiAlong φ (eta φ p) p.1 = xiAlong φ (eta φ p) q.1 := by
    have h1 := congrArg Prod.fst he
    rwa [hodograph_fst_eq, hodograph_fst_eq, ← e] at h1
  have h1 := h.regionA_fst_lt hc hp hp0 hη
  have h2 := h.lt_regionB_fst hc hq (e ▸ hη)
  -- `ρ` is at distance `κ` of `ρ_c`
  have h3 : p.1 ≤ c.1 - (c.2 - τ) / M := by
    have h4 := h.rightTail_sub_le hM h1.le
    have h5 : c.2 - τ ≤ M * (c.1 - p.1) := by simp only [eta] at hη; linarith
    have h6 := (div_le_iff₀' hM0).2 h5
    linarith
  have h4 := (h.xiAlong_anti hη p.1).trans ((h.strictMono_xiAlong_contact hc).monotone h3)
  have h5 := h.sub_le_xiAlong hM hη q.1
  have h6 := h.strictMono_xiAlong_contact hc h2
  have h7 : M * (eta φ p - eta φ c) < xiAlong φ (eta φ c) c.1 - xiAlong φ (eta φ c) (c.1 - (c.2 - τ) / M) := by
    rw [← lt_div_iff₀' hM0]; linarith
  linarith

/-- **Separation, `ρ > r` on the right.** -/
theorem exists_sep_right : ∃ δ > 0, ∀ p ∈ regionA φ r c ρ₀, p.1 ≤ ρ₀ → ∀ q ∈ regionB φ r c, r < q.1 → eta φ c ≤ eta φ p →
    eta φ p < eta φ c + δ → hodograph φ φ p ≠ hodograph φ φ q := by
  obtain ⟨M, hM0, hM⟩ := h.exists_bound
  obtain ⟨hc1, -⟩ := h.contact_facts hc
  have hgap := h.strictMono_xiAlong_contact hc hc1.2
  refine ⟨(xiAlong φ (eta φ c) r - xiAlong φ (eta φ c) c.1) / M, div_pos (sub_pos.2 hgap) hM0, fun p hp hp0 q hq hqr hη hη' he ↦ ?_⟩
  have e : eta φ p = eta φ q := congrArg Prod.snd he
  have e' : xiAlong φ (eta φ p) p.1 = xiAlong φ (eta φ p) q.1 := by
    have h1 := congrArg Prod.fst he
    rwa [hodograph_fst_eq, hodograph_fst_eq, ← e] at h1
  have h1 := h.regionA_fst_lt hc hp hp0 hη
  have h4 := (h.xiAlong_anti hη p.1).trans ((h.strictMono_xiAlong_contact hc).monotone h1.le)
  have h5 := h.sub_le_xiAlong hM hη q.1
  have h6 := h.strictMono_xiAlong_contact hc hqr
  have h7 : M * (eta φ p - eta φ c) < xiAlong φ (eta φ c) r - xiAlong φ (eta φ c) c.1 := by
    rw [← lt_div_iff₀' hM0]; linarith
  linarith

/-! ### Unions -/

/-- **A past set in `V_a` and a past set in `V_b`, separated, give a region.** -/
theorem isGHDRegion_union (hρ₀ : r + (∫ s, deriv φ s ^ 2) ≤ ρ₀) {A B : Opens (ℝ × ℝ)} (hA : IsPastRegion A) (hB : IsPastRegion B)
    (hA' : (A : Set (ℝ × ℝ)) ⊆ regionA φ r c ρ₀) (hB' : (B : Set (ℝ × ℝ)) ⊆ regionB φ r c)
    (hsep : ∀ p ∈ A, p.1 ≤ ρ₀ → ∀ q ∈ B, eta φ c ≤ eta φ p → eta φ p = eta φ q → hodograph φ φ p ≠ hodograph φ φ q)
    (hlev : ∀ p, (hodographPt φ φ p).1 = -T → p ∈ A ⊔ B) : IsGHDRegion φ φ (-T) (A ⊔ B) := by
  have hr0 : r ≤ ρ₀ := by have : 0 ≤ ∫ s, deriv φ s ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _; linarith
  -- a point of `A` and one of `B`
  have key : ∀ p ∈ A, ∀ q ∈ B, hodograph φ φ p = hodograph φ φ q → p = q := fun p hp q hq he ↦ by
    have e : eta φ p = eta φ q := congrArg Prod.snd he
    rcases lt_or_ge (eta φ p) (eta φ c) with h1 | h1
    · exact h.injOn_regionB hc (.inl (.inl h1)) (hB' hq) he
    rcases le_or_gt p.1 ρ₀ with h2 | h2
    · exact absurd he (hsep p hp h2 q hq h1 e)
    · exact h.injOn_regionB hc (.inl (.inr (hr0.trans_lt h2))) (hB' hq) he
  refine ⟨hA.union hB, ?_, ?_, hlev⟩
  · rintro p (hp | hp) q (hq | hq) he
    exacts [h.injOn_regionA hc hρ₀ (hA' hp) (hA' hq) he, key p hp q hq he, (key q hq p hp he.symm).symm, h.injOn_regionB hc (hB' hp) (hB' hq) he]
  · rintro p (hp | hp)
    · refine (h.outside _ _ ?_).ne
      rcases le_or_gt p.1 ρ₀ with h1 | h1
      · simpa [eta] using h.regionA_left hc (hA' hp) h1 le_rfl
      · nlinarith [sq_nonneg p.2, h.pos]
    · exact (h.outside _ _ (by simpa [eta] using h.regionB_right hc (hB' hp) le_rfl)).ne

omit hc in
theorem isOpen_regionACut (τ : ℝ) : IsOpen (regionACut φ r c ρ₀ τ) :=
  h.isOpen_regionA.inter ((isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_fst))

omit hc in
theorem isOpen_regionBCut (δ : ℝ) : IsOpen (regionBCut φ r c δ) := h.isOpen_regionB.inter (isOpen_lt h.continuous_eta continuous_const)

theorem isPastRegion_regionACut (τ : ℝ) : IsPastRegion ⟨regionACut φ r c ρ₀ τ, h.isOpen_regionACut τ⟩ := fun p hp q h1 h2 ↦
  ⟨h.isPastRegion_regionA hc p hp.1 q h1 h2, hp.2.imp (fun h3 ↦ lt_of_le_of_lt h2 h3) fun h3 ↦ lt_of_lt_of_le h3 h1⟩

theorem isPastRegion_regionBCut (δ : ℝ) : IsPastRegion ⟨regionBCut φ r c δ, h.isOpen_regionBCut δ⟩ := fun p hp q h1 h2 ↦
  ⟨h.isPastRegion_regionB hc p hp.1 q h1 h2, (h.eta_mono h1 h2).trans_lt hp.2⟩

omit h hc in
/-- The curve `x⁰ ∘ Ψ = -T` is in `{σ < -r} ∪ {ρ > ρ₀}` for `T > ρ₀ ≥ r`. -/
theorem _root_.Lorentz.Quasilinear.BornInfeld.level_mem (hr : r ≤ ρ₀) (hT : ρ₀ < T) {p : ℝ × ℝ} (hp : (hodographPt φ φ p).1 = -T) : p.2 < -r ∨ ρ₀ < p.1 := by
  have h2 := rightTail_nonneg (φ := φ) p.1
  have h3 : 0 ≤ ∫ x in Iic p.2, deriv φ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h4 : (p.2 + rightTail φ p.1 - (p.1 - ∫ x in Iic p.2, deriv φ x ^ 2)) / 2 = -T := by
    rw [hodographPt, nullCoord_symm_apply] at hp; exact hp
  rcases lt_or_ge ρ₀ p.1 with h5 | h5
  · exact .inr h5
  · exact .inl (by linarith)

omit hc in
theorem rightTail_strictAntiOn : StrictAntiOn (rightTail φ) (Icc (-r) r) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) h.continuous_rightTail.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [(h.hasDerivAt_rightTail x).deriv]
    linarith [h.deriv_pos x (abs_lt.2 hx)]

/-! ### `V_a` and `V_b` can be enlarged -/

/-- **A region strictly larger than `V_a`**: `V_a ∪ {ρ > r, η < η_min + δ}`. -/
theorem exists_larger_regionA (hρ₀ : r + (∫ s, deriv φ s ^ 2) ≤ ρ₀) (hT : ρ₀ < T) :
    ∃ V : Opens (ℝ × ℝ), IsGHDRegion φ φ (-T) V ∧ (⟨regionA φ r c ρ₀, h.isOpen_regionA⟩ : Opens (ℝ × ℝ)) < V := by
  obtain ⟨hc1, hc2, -⟩ := h.contact_facts hc
  obtain ⟨δ, hδ, hsep⟩ := h.exists_sep_right hc (ρ₀ := ρ₀)
  have hr0 : r < ρ₀ := by
    have h1 := h.rightTail_strictAntiOn ⟨by linarith [h.pos], h.pos.le⟩ ⟨by linarith [h.pos], le_rfl⟩ h.pos
    linarith [rightTail_nonneg (φ := φ) r, h.rightTail_le 0]
  let R : Opens (ℝ × ℝ) := ⟨{p | r < p.1}, isOpen_lt continuous_const continuous_fst⟩
  have hR : IsPastRegion R := fun p hp q h1 _ ↦ lt_of_lt_of_le (show r < p.1 from hp) h1
  refine ⟨⟨regionA φ r c ρ₀, h.isOpen_regionA⟩ ⊔ (⟨regionBCut φ r c δ, h.isOpen_regionBCut δ⟩ ⊓ R),
    h.isGHDRegion_union hc hρ₀ (h.isPastRegion_regionA hc) ((h.isPastRegion_regionBCut hc δ).inter hR) subset_rfl (fun q hq ↦ hq.1.1)
      (fun p hp hp0 q hq hη e ↦ hsep p hp hp0 q hq.1.1 hq.2 hη (e ▸ hq.1.2)) fun p hp ↦ ?_, lt_of_le_of_ne le_sup_left fun he ↦ ?_⟩
  · rcases level_mem hr0.le hT hp with h1 | h1
    exacts [.inl (.inl (.inl (.inr h1))), .inl (.inr h1)]
  · -- the point of the level set of `η_min` with `ρ = ρ₀`
    let q : ℝ × ℝ := (ρ₀, eta φ c - rightTail φ ρ₀)
    have hq : eta φ q = eta φ c := by simp [eta, q]
    have h1 : q ∈ (⟨regionA φ r c ρ₀, h.isOpen_regionA⟩ : Opens (ℝ × ℝ)) := by
      rw [he]
      exact .inr ⟨⟨.inl (.inr hr0), show eta φ q < eta φ c + δ by linarith⟩, hr0⟩
    have h2 := h.regionA_fst_lt hc h1 le_rfl hq.ge
    exact absurd h2 (not_lt.2 (hc1.2.le.trans hr0.le))

/-- **A region strictly larger than `V_b`**: `V_b` with the points of `V_a` such that `σ < τ` and `η < η_min + δ`, for some `τ < σ_c`. -/
theorem exists_larger_regionB (hρ₀ : r + (∫ s, deriv φ s ^ 2) ≤ ρ₀) (hT : r < T) (hT' : (∫ s, deriv φ s ^ 2) - eta φ c < T) :
    ∃ V : Opens (ℝ × ℝ), IsGHDRegion φ φ (-T) V ∧ (⟨regionB φ r c, h.isOpen_regionB⟩ : Opens (ℝ × ℝ)) < V := by
  obtain ⟨hc1, hc2, -⟩ := h.contact_facts hc
  -- a point of the level set of `η_min`, to the left
  let p : ℝ × ℝ := (c.1 / 2, eta φ c - rightTail φ (c.1 / 2))
  have hp1 : 0 < p.1 := half_pos hc1.1
  have hp2 : p.1 < c.1 := half_lt_self hc1.1
  have hpη : eta φ p = eta φ c := by simp [eta, p]
  have hpσ : p.2 < c.2 := by
    have h1 := h.rightTail_strictAntiOn ⟨by linarith [h.pos], by linarith [hc1.2]⟩ ⟨by linarith [hc1.1, h.pos], hc1.2.le⟩ hp2
    simp only [eta] at hpη; linarith
  obtain ⟨τ, hpτ, hτ⟩ := exists_between hpσ
  obtain ⟨δ, hδ, hsep⟩ := h.exists_sep_left hc (ρ₀ := ρ₀) hτ
  let L : Opens (ℝ × ℝ) := ⟨{p | eta φ p < eta φ c + δ}, isOpen_lt h.continuous_eta continuous_const⟩
  have hL : IsPastRegion L := fun p hp q h1 h2 ↦ (h.eta_mono h1 h2).trans_lt hp
  refine ⟨(⟨regionACut φ r c ρ₀ τ, h.isOpen_regionACut τ⟩ ⊓ L) ⊔ ⟨regionB φ r c, h.isOpen_regionB⟩,
    h.isGHDRegion_union hc hρ₀ ((h.isPastRegion_regionACut hc τ).inter hL) (h.isPastRegion_regionB hc) (fun q hq ↦ hq.1.1) subset_rfl
      (fun p hp hp0 q hq hη _ ↦ hsep p hp.1.1 hp0 (hp.1.2.resolve_right (not_lt.2 hp0)) q hq hη hp.2)
      fun p hp ↦ .inr ((h.isGHDRegion_regionB hc hT hT').level p hp), lt_of_le_of_ne le_sup_right fun he ↦ ?_⟩
  have h1 : p ∈ (⟨regionB φ r c, h.isOpen_regionB⟩ : Opens (ℝ × ℝ)) := by
    rw [he]
    exact .inl ⟨⟨.inl (.inr ⟨⟨⟨hp1, hp2⟩, h.outside_of_eta_eq hc hpη hp2.ne⟩, hpσ⟩), .inl hpτ⟩, show eta φ p < eta φ c + δ by linarith⟩
  exact lt_asymm hp2 (h.lt_regionB_fst hc h1 hpη.ge)

/-! ### The infinite family -/

/-- The region `V(τ, δ)`: the points of `V_a` with `σ < τ` or `ρ > ρ₀`, and those of `V_b` with `η < η_min + δ`. -/
def regionCut (τ δ : ℝ) (_h : IsBump φ r) (c : ℝ × ℝ) (ρ₀ : ℝ) : Opens (ℝ × ℝ) :=
  ⟨regionACut φ r c ρ₀ τ, _h.isOpen_regionACut τ⟩ ⊔ ⟨regionBCut φ r c δ, _h.isOpen_regionBCut δ⟩

/-- For `-r < τ < σ_c` and `δ` small, `V(τ, δ)` is a region. -/
theorem exists_isGHDRegion_regionCut (hρ₀ : r + (∫ s, deriv φ s ^ 2) ≤ ρ₀) (hT : ρ₀ < T) {τ : ℝ} (hτ : -r < τ) (hτ' : τ < c.2) :
    ∃ δ > 0, IsGHDRegion φ φ (-T) (regionCut τ δ h c ρ₀) := by
  have hr0 : r ≤ ρ₀ := by have : 0 ≤ ∫ s, deriv φ s ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _; linarith
  obtain ⟨δ, hδ, hsep⟩ := h.exists_sep_left hc (ρ₀ := ρ₀) hτ'
  refine ⟨δ, hδ, h.isGHDRegion_union hc hρ₀ (h.isPastRegion_regionACut hc τ) (h.isPastRegion_regionBCut hc δ) (fun q hq ↦ hq.1) (fun q hq ↦ hq.1)
    (fun p hp hp0 q hq hη e ↦ hsep p hp.1 hp0 (hp.2.resolve_right (not_lt.2 hp0)) q hq.1 hη (e ▸ hq.2)) fun p hp ↦ .inl ?_⟩
  rcases level_mem hr0 hT hp with h1 | h1
  exacts [⟨.inl (.inl (.inr h1)), .inl (lt_trans h1 hτ)⟩, ⟨.inr h1, .inr h1⟩]

/-- **An infinite family of regions, two by two with a crossing**: for `n < m` a point has a preimage in `V_m` and a different one in `V_n`. -/
theorem exists_family (hρ₀ : r + (∫ s, deriv φ s ^ 2) ≤ ρ₀) (hT : ρ₀ < T) : ∃ V : ℕ → Opens (ℝ × ℝ), (∀ n, IsGHDRegion φ φ (-T) (V n)) ∧
    ∀ n m, n < m → ∃ p ∈ V m, ∃ q ∈ V n, p ≠ q ∧ hodograph φ φ p = hodograph φ φ q := by
  obtain ⟨-, hc2, -⟩ := h.contact_facts hc
  let X := {τ : ℝ // -r < τ ∧ τ < c.2}
  choose δ hδ hV using fun τ : X ↦ h.exists_isGHDRegion_regionCut hc hρ₀ hT τ.2.1 τ.2.2
  -- the crossing for `τ`, and the next value of `τ`
  have step : ∀ τ : X, ∃ τ' : X, τ.1 ≤ τ'.1 ∧ ∃ p ∈ regionA φ r c ρ₀, p.2 < τ'.1 ∧ ∃ q ∈ regionCut τ.1 (δ τ) h c ρ₀, p ≠ q ∧ hodograph φ φ p = hodograph φ φ q := fun τ ↦ by
    obtain ⟨p, hp, q, hq, h1, h2, h3, h4⟩ := h.exists_crossing_lt hc ρ₀ (hδ τ)
    obtain ⟨τ', h5, h6⟩ := exists_between (max_lt h1 τ.2.2)
    obtain ⟨h7, h8⟩ := max_lt_iff.1 h5
    exact ⟨⟨τ', τ.2.1.trans h8, h6⟩, h8.le, p, hp, h7, q, .inr ⟨hq, h2⟩, h3, h4⟩
  choose f hf hcross using step
  obtain ⟨τ₀, h1, h2⟩ := exists_between hc2.1
  let s : ℕ → X := fun n ↦ f^[n] ⟨τ₀, h1, h2⟩
  have hs : ∀ n, s (n + 1) = f (s n) := fun n ↦ Function.iterate_succ_apply' f n _
  have hmono : Monotone fun n ↦ (s n).1 := monotone_nat_of_le_succ fun n ↦ by rw [hs]; exact hf _
  refine ⟨fun n ↦ regionCut (s n).1 (δ (s n)) h c ρ₀, fun n ↦ hV _, fun n m hnm ↦ ?_⟩
  obtain ⟨p, hp, h3, q, hq, h4, h5⟩ := hcross (s n)
  refine ⟨p, .inl ⟨hp, .inl (lt_of_lt_of_le h3 ?_)⟩, q, hq, h4, h5⟩
  rw [← hs]
  exact hmono hnm

end IsBump

end BornInfeld

end Quasilinear

end Lorentz
