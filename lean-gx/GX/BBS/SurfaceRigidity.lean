import GX.BBS.CauchyEmbedding
import GX.BBS.AdSGeodesics

/-!
# BBS § 6.5, step (a) of `bbslem:coincide`: an element of `G_κ` fixing pointwise a piece of an immersed surface of `X_κ` is `1`, every κ; two isometric embeddings agreeing on a space-like surface agree near each of its regular points

Target `T-bbs-s6-surface-rigidity` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214,
DEC-276 (c); `papers/bbs/NOTES-3+1.md` N19 § 4). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
the proof of `bbslem:coincide`, l.2605–2608. No ledger label is anchored here (a lemma under the
printed proof, which uses the exponential map instead, l.2610–2618): `bbslem:coincide` is not
marked. Imports the strict `GX.BBS.CauchyEmbedding` and `GX.BBS.AdSGeodesics` (lean-causal only
through them, DEC-33). 0 `sorry`; standard axioms only.

* **The linear algebra, every κ and every d.** `GX.kGroup_eq_one_of_fixes`: an element `g` of
  `G_κ = kGroup κ d` fixing a point `p ∈ X_κ` and a subspace `P` of `T_p X_κ = p^⊥` (for
  `kPolar κ`) of dimension `≥ d` (a hyperplane of the tangent space) is `1`. Neither the
  type of `P` (space-like, time-like or degenerate) nor the time-orientation clause of `kGroup`
  is used. For `d = 2`: `GX.kGroup_eq_one_of_fixes_pair` (two linearly independent tangent
  vectors).
* **The surface.** `GX.kGroup_eq_one_of_eventuallyEq` (a map `f` into `X_κ` near `u₀`,
  differentiable at `u₀`, whose differential has rank `≥ d`, fixed pointwise by `g` near `u₀`);
  in the target's form `GX.kGroup_eq_one_of_eqOn_surface` (`f` differentiable on an open
  `D ⊆ ℝ²`, `f(D) ⊆ X_κ`, `fderiv f` injective at some `u₀ ∈ D`, `g` fixing `f(D)` pointwise)
  and `GX.kGroup_eq_one_of_eqOn_spacelike` (the differential at `u₀` positive definite for
  `kMetric κ`).
* **The corollary.** `GX.SingularChartStructure.IsIso.eventuallyEq_of_eqOn_spacelikeC1`: two
  isomorphisms of singular κ-structures `ψ₁`, `ψ₂` agreeing on a `C¹` space-like surface `T`
  (`IsSpacelikeC1`) agree on a neighbourhood of every regular point of `T` in both sources; for
  isometric embeddings (`CauchyEmbedding.IsIsometricEmbedding`)
  `GX.SingularChartStructure.IsIsometricEmbedding.eventuallyEq_of_eqOn_spacelikeC1`.
* **Tools.** `GX.kMetricBil` (the polar form of `kMetric κ`), `GX.kMetric_add_eq`,
  `GX.kMetricBil_map` (`G_κ` preserves it on `T_p`), `GX.eq_zero_of_kMetricBil_tangent` (it is
  non-degenerate on every `T_p X_κ`, every κ), `GX.kPolar_fderiv_eq_zero_of_eventually`
  (the differential of a map into `X_κ` is tangent, every d, pointwise hypotheses).
* **Instances.** `GX.surfaceRigidity_pair_instance` (every κ: `p₀`, `(0,(0,e₀))`,
  `(0,(0,e₁))` satisfy the hypotheses of `kGroup_eq_one_of_fixes_pair`);
  `GX.surfaceRigidity_sheet_instance` (κ = 0: `u ↦ (1, (0, u))` on `ℝ²` satisfies those of
  `kGroup_eq_one_of_eqOn_spacelike`); `GX.surfaceRigidity_embedding_instance` (κ = 0: the
  identity of `sheetStructure` twice, with `T = {t = 0}`). **Negative instance**
  `GX.exists_kGroup_ne_one_fix_timelike_line`: the rotation by `π` about the time-like geodesic
  `t ↦ (1, (t, 0))` of `X_0` is a non-trivial element of `kGroup 0 2` fixing it pointwise, so a
  fixed set of rank one does not suffice.

> If $x'$, $y'$ are points in $M'$ sufficiently near to $S'$, say, in the future of $S'$, then
> they are equal if and only if the intersections $I^-(x') \cap S'$ and $I^-(y') \cap S'$ are
> equal. Apply this observation to $i_1(x)$, $i_2(x)$ for $x$ near $S$: we obtain that $i_1$,
> $i_2$ coincide in a neighborhood of $S$. (l.2605–2608)

## Hypothesis checklist

| the block (T-bbs-s6-surface-rigidity) | here |
|---|---|
| `g ∈ G_κ` (`kGroup κ 2`) | ⚠ weakened: `kGroup κ d`, every `d`; the time-orientation clause is not used |
| `f` `C¹` on an open non-empty `D ⊆ ℝ²` | ⚠ weakened: differentiable on `D` (`kGroup_eq_one_of_eqOn_surface`); at `u₀` only, `f ∈ X_κ` and `g f = f` near `u₀` (`kGroup_eq_one_of_eventuallyEq`), any normed domain |
| differential somewhere injective with space-like image | ⚠ weakened: injective at `u₀` suffices (rank `≥ d`); space-like form `kGroup_eq_one_of_eqOn_spacelike` |
| `g` fixes `f(D)` pointwise | ✓ |
| two isometric embeddings agreeing on a space-like surface `T` agree near each regular point | ✓ `IsIsometricEmbedding.eventuallyEq_of_eqOn_spacelikeC1`, `T` only `IsSpacelikeC1` (no closedness, edgelessness, acausality) |

## SCOPE (disclosed)

* **(a)** Not here: the rest of `bbslem:coincide` (the identity principle along the regular part,
  the singular points, T-bbs-s6-coincide).
* **(b)** The corollary is local at regular points of `T`: at a singular point of `T` there is no
  chart, and `IsSpacelikeC1` says nothing there.
* **(c)** The route is the planner's (N19 § 4), with one change: instead of splitting on `κ = 0`
  and using that `T` is space-like, the proof works in `T_p X_κ` with the polar form
  `kMetricBil` of the metric, which `G_κ` preserves there (the metric clause of `kGroup`) and
  which is non-degenerate on `T_p X_κ` for every κ (`eq_zero_of_kMetricBil_tangent`). So the
  fixed tangent hyperplane may be of any type; only its dimension matters.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
(through the strict GX modules imported).
-/

noncomputable section

open Set Filter Topology Module

namespace GX

variable {d : ℕ}

/-! ## 1. The polar form of the metric -/

/-- **The polar form of `kMetric κ`**: `v₀ w₀ / κ + ⟨v_w, w_w⟩` (Lean's `x / 0 = 0` at κ = 0). -/
def kMetricBil (κ : ℝ) (d : ℕ) : LinearMap.BilinForm ℝ (KAmb d) :=
  LinearMap.mk₂ ℝ (fun v w => v.1 * w.1 / κ + Causal.Flat.minkB v.2 w.2)
    (fun a b c => by
      simp only [Causal.Flat.minkB, Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun r a b => by
      simp only [Causal.Flat.minkB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        real_inner_smul_left]; ring)
    (fun a b c => by
      simp only [Causal.Flat.minkB, Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun r a b => by
      simp only [Causal.Flat.minkB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        real_inner_smul_right]; ring)

theorem kMetricBil_apply (κ : ℝ) (v w : KAmb d) :
    kMetricBil κ d v w = v.1 * w.1 / κ + Causal.Flat.minkB v.2 w.2 := rfl

theorem kMetricBil_self (κ : ℝ) (v : KAmb d) : kMetricBil κ d v v = kMetric κ v := by
  rw [kMetricBil_apply, kMetric, Causal.Flat.minkQ_eq_minkB, sq]

theorem kMetricBil_comm (κ : ℝ) (v w : KAmb d) : kMetricBil κ d v w = kMetricBil κ d w v := by
  rw [kMetricBil_apply, kMetricBil_apply, Causal.Flat.minkB_comm, mul_comm v.1]

/-- Polarisation of `kMetric κ`. -/
theorem kMetric_add_eq (κ : ℝ) (v w : KAmb d) :
    kMetric κ (v + w) = kMetric κ v + 2 * kMetricBil κ d v w + kMetric κ w := by
  rw [← kMetricBil_self, ← kMetricBil_self, ← kMetricBil_self]
  simp only [map_add, LinearMap.add_apply]
  rw [kMetricBil_comm κ w v]
  ring

/-- **`G_κ` preserves the polar form of the metric on `T_p X_κ`.** -/
theorem kMetricBil_map {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} (hg : g ∈ kGroup κ d) {p : KAmb d}
    (hp : p ∈ kModel κ d) {v w : KAmb d} (hv : kPolar κ p v = 0) (hw : kPolar κ p w = 0) :
    kMetricBil κ d (g v) (g w) = kMetricBil κ d v w := by
  have hvw : kPolar κ p (v + w) = 0 := by
    rw [← kPolarBil_apply, map_add, kPolarBil_apply, kPolarBil_apply, hv, hw, add_zero]
  have h1 := hg.2.1 p hp v hv
  have h2 := hg.2.1 p hp w hw
  have h3 := hg.2.1 p hp (v + w) hvw
  rw [map_add, kMetric_add_eq, kMetric_add_eq, h1, h2] at h3
  linarith

/-- **The metric is non-degenerate on every tangent space `T_p X_κ`, every κ.** -/
theorem eq_zero_of_kMetricBil_tangent {κ : ℝ} {p t : KAmb d} (hp : p ∈ kModel κ d)
    (ht : kPolar κ p t = 0) (h : ∀ s, kPolar κ p s = 0 → kMetricBil κ d t s = 0) : t = 0 := by
  have hp1 : kPolar κ p p = 1 := by rw [kPolar_self]; exact hp
  -- `κ · B(t, p) = 0`: it is `kPolar κ t p` for `κ ≠ 0`
  have hκt : κ * kMetricBil κ d t p = 0 := by
    by_cases hκ : κ = 0
    · rw [hκ, zero_mul]
    · have htp : kPolar κ t p = 0 := by rw [kPolar_comm]; exact ht
      rw [kMetricBil_apply, mul_add, mul_div_cancel₀ _ hκ]
      simpa [kPolar] using htp
  -- the spatial part: `B(t, (0, w) − B_κ(p, (0, w)) p) = ⟨t_w, w⟩`
  have hw : ∀ w : Causal.Minkowski d, Causal.Flat.minkB t.2 w = 0 := by
    intro w
    set c := kPolar κ p ((0 : ℝ), w)
    have hs : kPolar κ p (((0 : ℝ), w) - c • p) = 0 := by
      rw [← kPolarBil_apply, map_sub, map_smul, kPolarBil_apply, kPolarBil_apply, hp1]
      simp [c]
    have := h _ hs
    rw [map_sub, map_smul, kMetricBil_apply] at this
    have hc : c = κ * Causal.Flat.minkB p.2 w := by simp [c, kPolar]
    have hc' : c * kMetricBil κ d t p = 0 := by
      rw [hc, mul_comm κ, mul_assoc, hκt, mul_zero]
    simpa [hc'] using this
  have ht2 : t.2 = 0 := by
    have := hw (-t.2.1, t.2.2)
    simp only [Causal.Flat.minkB, real_inner_self_eq_norm_sq] at this
    have h1 : t.2.1 = 0 := by nlinarith [sq_nonneg t.2.1, sq_nonneg ‖t.2.2‖]
    have h2 : ‖t.2.2‖ = 0 := by nlinarith [sq_nonneg t.2.1, sq_nonneg ‖t.2.2‖]
    exact Prod.ext h1 (norm_eq_zero.1 h2)
  have ht1 : t.1 = 0 := by
    have htp : p.1 * t.1 = 0 := by simpa [kPolar, ht2, Causal.Flat.minkB] using ht
    by_cases hp0 : p.1 = 0
    · have hκ : κ ≠ 0 := by
        rintro rfl
        have : kForm 0 p = 1 := hp
        simp [kForm, hp0] at this
      have hs : kPolar κ p ((1 : ℝ), (0 : Causal.Minkowski d)) = 0 := by
        simp [kPolar, hp0, Causal.Flat.minkB]
      have := h _ hs
      simp only [kMetricBil_apply, ht2, mul_one] at this
      simpa [Causal.Flat.minkB, hκ] using this
    · exact (mul_eq_zero.1 htp).resolve_left hp0
  exact Prod.ext ht1 ht2

/-! ## 2. The linear algebra -/

/-- **An element of `G_κ` fixing a point `p ∈ X_κ` and a tangent subspace of dimension `≥ d` at
`p` is `1`**, every κ, every `d`. -/
theorem kGroup_eq_one_of_fixes {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} (hg : g ∈ kGroup κ d)
    {p : KAmb d} (hp : p ∈ kModel κ d) {P : Submodule ℝ (KAmb d)}
    (hPT : ∀ v ∈ P, kPolar κ p v = 0) (hPd : d ≤ finrank ℝ P) (hgp : g p = p)
    (hgP : ∀ v ∈ P, g v = v) : g = 1 := by
  have hp1 : kPolar κ p p = 1 := by rw [kPolar_self]; exact hp
  have hpol : ∀ (x y : KAmb d) (c : ℝ), kPolar κ p (x + c • y) = kPolar κ p x + c * kPolar κ p y :=
    fun x y c => by rw [← kPolarBil_apply, map_add, map_smul]; simp
  have hpP : p ∉ P := fun h => by
    have := hPT p h; rw [hp1] at this; exact one_ne_zero this
  set W := P ⊔ Submodule.span ℝ {p} with hWdef
  have hpW : p ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self p)
  have hWfix : ∀ x ∈ W, g x = x := by
    intro x hx
    obtain ⟨w, hw, c, rfl⟩ := mem_sup_span_singleton hx
    rw [map_add, map_smul, hgP w hw, hgp]
  -- a tangent vector of `W` lies in `P`
  have hWP : ∀ x ∈ W, kPolar κ p x = 0 → x ∈ P := by
    intro x hx hxt
    obtain ⟨w, hw, c, rfl⟩ := mem_sup_span_singleton hx
    rw [hpol, hPT w hw, hp1] at hxt
    have hc : c = 0 := by linarith
    simpa [hc] using hw
  by_cases hWtop : W = ⊤
  · exact LinearEquiv.ext fun x => hWfix x (hWtop ▸ Submodule.mem_top)
  obtain ⟨n, hn⟩ : ∃ n, n ∉ W := by
    by_contra h
    push Not at h
    exact hWtop (eq_top_iff.2 fun x _ => h x)
  have htop : W ⊔ Submodule.span ℝ {n} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := finrank_sup_span_singleton hn
    have h2 : finrank ℝ W = finrank ℝ P + 1 := finrank_sup_span_singleton hpP
    have h3 := Submodule.finrank_le (W ⊔ Submodule.span ℝ {n})
    rw [finrank_kAmb] at h3 ⊢
    omega
  -- a linear form `ψ` vanishing on `W` with `ψ n = 1`
  obtain ⟨φ, hφn, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  set ψ : KAmb d →ₗ[ℝ] ℝ := (φ n)⁻¹ • φ with hψdef
  have hψn : ψ n = 1 := by simp [ψ, inv_mul_cancel₀ hφn]
  have hψW : ∀ w ∈ W, ψ w = 0 := fun w hw => by
    have : φ w ∈ W.map φ := Submodule.mem_map_of_mem hw
    rw [hφW, Submodule.mem_bot] at this
    simp [ψ, this]
  have hdec : ∀ x, ∃ w ∈ W, x = w + ψ x • n := by
    intro x
    obtain ⟨w, hw, c, rfl⟩ := mem_sup_span_singleton (htop ▸ Submodule.mem_top : x ∈ _)
    refine ⟨w, hw, ?_⟩
    rw [map_add, map_smul, hψW w hw, hψn, smul_eq_mul, mul_one, zero_add]
  set u := g n - n with hudef
  have hgx : ∀ x, g x = x + ψ x • u := by
    intro x
    obtain ⟨w, hw, hx⟩ := hdec x
    rw [hx, map_add, map_smul, hWfix w hw, map_add, map_smul, hψW w hw, hψn, zero_add,
      smul_eq_mul, mul_one, hudef, smul_sub]
    abel
  -- the determinant: `g = id + u ⊗ ψ`, so `det g = 1 + ψ u`
  have hψu : ψ u = 0 := by
    have hlin : (g : KAmb d →ₗ[ℝ] KAmb d) =
        LinearMap.id + LinearMap.toSpanSingleton ℝ (KAmb d) u ∘ₗ ψ :=
      LinearMap.ext fun x => by simp [hgx x]
    have hdet := hg.2.2.1
    rw [hlin, det_id_add_comp, LinearMap.det_ring] at hdet
    simp at hdet
    exact hdet
  have huW : u ∈ W := by
    obtain ⟨w, hw, hu⟩ := hdec u
    rw [hψu, zero_smul, add_zero] at hu
    rw [hu]; exact hw
  have hut : kPolar κ p u = 0 := by
    have := kPolar_map (g := (g : KAmb d →ₗ[ℝ] KAmb d)) hg.1 p n
    simp only [LinearEquiv.coe_coe, hgp] at this
    rw [hudef, show g n - n = g n + (-1 : ℝ) • n by simp [sub_eq_add_neg], hpol, this]
    ring
  have huP : u ∈ P := hWP u huW hut
  -- a tangent complement `t` of `P`
  set t := n + (-kPolar κ p n) • p with htdef
  have htt : kPolar κ p t = 0 := by rw [hpol, hp1]; ring
  have hψt : ψ t = 1 := by rw [map_add, map_smul, hψW p hpW, smul_zero, add_zero, hψn]
  have hgt : g t = t + u := by rw [hgx t, hψt, one_smul]
  have hMB := fun {v w : KAmb d} => kMetricBil_map (d := d) hg hp (v := v) (w := w)
  have hus : ∀ s ∈ P, kMetricBil κ d u s = 0 := by
    intro s hs
    have := hMB htt (hPT s hs)
    rw [hgt, hgP s hs, map_add, LinearMap.add_apply] at this
    linarith
  have huu : kMetricBil κ d u u = 0 := hus u huP
  have hut' : kMetricBil κ d u t = 0 := by
    have := hMB htt htt
    rw [hgt] at this
    simp only [map_add, LinearMap.add_apply] at this
    rw [huu, kMetricBil_comm κ t u] at this
    linarith
  have hu0 : u = 0 := by
    refine eq_zero_of_kMetricBil_tangent hp hut fun s hs => ?_
    have hs' : s + (-ψ s) • t ∈ P := by
      refine hWP _ ?_ (by rw [hpol, hs, htt]; ring)
      obtain ⟨w, hw, hsw⟩ := hdec (s + (-ψ s) • t)
      have : ψ (s + (-ψ s) • t) = 0 := by
        rw [map_add, map_smul, hψt, smul_eq_mul]; ring
      rw [this, zero_smul, add_zero] at hsw
      rw [hsw]; exact hw
    have := hus _ hs'
    rw [map_add, map_smul, hut'] at this
    simpa using this
  exact LinearEquiv.ext fun x => by rw [hgx x, hu0, smul_zero, add_zero]; rfl

/-- **`d = 2`: fixing `p` and two linearly independent tangent vectors at `p`.** -/
theorem kGroup_eq_one_of_fixes_pair {κ : ℝ} {g : KAmb 2 ≃ₗ[ℝ] KAmb 2} (hg : g ∈ kGroup κ 2)
    {p a b : KAmb 2} (hp : p ∈ kModel κ 2) (ha : kPolar κ p a = 0) (hb : kPolar κ p b = 0)
    (hab : LinearIndependent ℝ ![a, b]) (hgp : g p = p) (hga : g a = a) (hgb : g b = b) :
    g = 1 := by
  set P := Submodule.span ℝ (range ![a, b])
  have hrange : ∀ v ∈ range ![a, b], v = a ∨ v = b := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine kGroup_eq_one_of_fixes hg hp (P := P) (fun v hv => ?_) ?_ hgp (fun v hv => ?_)
  · have hle : P ≤ LinearMap.ker (kPolarBil κ 2 p) := by
      refine Submodule.span_le.2 fun w hw => ?_
      rcases hrange w hw with rfl | rfl
      · exact LinearMap.mem_ker.2 ha
      · exact LinearMap.mem_ker.2 hb
    exact LinearMap.mem_ker.1 (hle hv)
  · rw [finrank_span_eq_card hab]; simp
  · have heq : EqOn (g : KAmb 2 →ₗ[ℝ] KAmb 2) (LinearMap.id : KAmb 2 →ₗ[ℝ] KAmb 2)
        (range ![a, b]) := by
      intro w hw
      rcases hrange w hw with rfl | rfl
      · exact hga
      · exact hgb
    exact LinearMap.eqOn_span heq hv

/-! ## 3. The surface -/

/-- **The differential of a map into `X_κ` is tangent** (pointwise form, every `d`): if `f` is
differentiable at `u` and takes its values in `X_κ` near `u`, then `kPolar κ (f u) (df_u v) = 0`. -/
theorem kPolar_fderiv_eq_zero_of_eventually {κ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → KAmb d} {u : E} (hf : DifferentiableAt ℝ f u)
    (h1 : ∀ᶠ y in 𝓝 u, f y ∈ kModel κ d) (v : E) :
    kPolar κ (f u) (fderiv ℝ f u v) = 0 := by
  set w := fderiv ℝ f u v
  have hfu : HasFDerivAt f (fderiv ℝ f u) u := hf.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hc : HasDerivAt (fun t : ℝ => f (u + t • v)) w 0 := by
    have hfu' : HasFDerivAt f (fderiv ℝ f u) (u + (0 : ℝ) • v) := by simpa using hfu
    exact hfu'.comp_hasDerivAt (0 : ℝ) hl
  set c := fun t : ℝ => f (u + t • v)
  have hc0 : c 0 = f u := by simp [c]
  have h1' : HasDerivAt (fun t => (c t).1) w.1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := c 0)).comp_hasDerivAt (0 : ℝ) hc
  have h21 : HasDerivAt (fun t => (c t).2.1) w.2.1 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
      (ContinuousLinearMap.snd ℝ ℝ (Causal.Minkowski d))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have h22 : HasDerivAt (fun t => (c t).2.2) w.2.2 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp
      (ContinuousLinearMap.snd ℝ ℝ (Causal.Minkowski d))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hfun : (fun t => kForm κ (c t)) =
      fun t => (c t).1 * (c t).1 + κ * (-((c t).2.1 * (c t).2.1) + ‖(c t).2.2‖ ^ 2) := by
    funext t; simp only [kForm, Causal.Flat.minkQ]; ring
  have hg : HasDerivAt (fun t => kForm κ (c t))
      (2 * ((c 0).1 * w.1 + κ * (-((c 0).2.1 * w.2.1) + inner ℝ (c 0).2.2 w.2.2))) 0 := by
    rw [hfun]
    refine ((h1'.mul h1').add (((h21.mul h21).neg.add h22.norm_sq).const_mul κ)).congr_deriv ?_
    ring
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), kForm κ (c t) = 1 := by
    have ht : Tendsto (fun t : ℝ => u + t • v) (𝓝 0) (𝓝 u) := by
      have := hl.continuousAt.tendsto
      simpa using this
    exact ht.eventually h1
  have hg0 : HasDerivAt (fun t => kForm κ (c t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev
  have := hg.unique hg0
  rw [hc0] at this
  simp only [kPolar, Causal.Flat.minkB]
  linarith

/-- **An element of `G_κ` fixing pointwise, near `u₀`, the image of a map into `X_κ` whose
differential at `u₀` has rank `≥ d` is `1`.** -/
theorem kGroup_eq_one_of_eventuallyEq {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} (hg : g ∈ kGroup κ d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → KAmb d} {u₀ : E}
    (hf : DifferentiableAt ℝ f u₀) (hX : ∀ᶠ u in 𝓝 u₀, f u ∈ kModel κ d)
    (hfix : ∀ᶠ u in 𝓝 u₀, g (f u) = f u)
    (hrank : d ≤ finrank ℝ (LinearMap.range (fderiv ℝ f u₀ : E →ₗ[ℝ] KAmb d))) : g = 1 := by
  set G : KAmb d →L[ℝ] KAmb d := LinearMap.toContinuousLinearMap (g : KAmb d →ₗ[ℝ] KAmb d)
  have hd : HasFDerivAt (fun u => G (f u)) (G.comp (fderiv ℝ f u₀)) u₀ :=
    G.hasFDerivAt.comp u₀ hf.hasFDerivAt
  have heq : (fun u => G (f u)) =ᶠ[𝓝 u₀] f := hfix
  have hdd : G.comp (fderiv ℝ f u₀) = fderiv ℝ f u₀ :=
    (heq.hasFDerivAt_iff.1 hd).unique hf.hasFDerivAt
  refine kGroup_eq_one_of_fixes hg hX.self_of_nhds (fun v hv => ?_) hrank hfix.self_of_nhds
    (fun v hv => ?_)
  · obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
    exact kPolar_fderiv_eq_zero_of_eventually hf hX w
  · obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
    exact congrArg (fun L : E →L[ℝ] KAmb d => L w) hdd

/-- **The target's form**: `f` differentiable on an open `D ⊆ ℝ²` with values in `X_κ`, its
differential injective at some `u₀ ∈ D`; an element of `G_κ` fixing `f(D)` pointwise is `1`. -/
theorem kGroup_eq_one_of_eqOn_surface {κ : ℝ} {g : KAmb 2 ≃ₗ[ℝ] KAmb 2} (hg : g ∈ kGroup κ 2)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin 2) → KAmb 2}
    (hf : DifferentiableOn ℝ f D) (hX : ∀ u ∈ D, f u ∈ kModel κ 2) {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hu₀ : u₀ ∈ D) (hinj : Function.Injective (fderiv ℝ f u₀))
    (hfix : ∀ u ∈ D, g (f u) = f u) : g = 1 := by
  have hD₀ : D ∈ 𝓝 u₀ := hD.mem_nhds hu₀
  refine kGroup_eq_one_of_eventuallyEq hg (hf.differentiableAt hD₀)
    (Filter.mem_of_superset hD₀ hX) (Filter.mem_of_superset hD₀ hfix) ?_
  have h := LinearMap.finrank_range_of_inj
    (f := ((fderiv ℝ f u₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] KAmb 2) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] KAmb 2)) hinj
  rw [finrank_euclideanSpace, Fintype.card_fin] at h
  exact h.symm.le

/-- **The space-like form**: the differential at `u₀` positive definite for `kMetric κ`. -/
theorem kGroup_eq_one_of_eqOn_spacelike {κ : ℝ} {g : KAmb 2 ≃ₗ[ℝ] KAmb 2} (hg : g ∈ kGroup κ 2)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin 2) → KAmb 2}
    (hf : DifferentiableOn ℝ f D) (hX : ∀ u ∈ D, f u ∈ kModel κ 2) {u₀ : EuclideanSpace ℝ (Fin 2)}
    (hu₀ : u₀ ∈ D) (hpos : ∀ v, v ≠ 0 → 0 < kMetric κ (fderiv ℝ f u₀ v))
    (hfix : ∀ u ∈ D, g (f u) = f u) : g = 1 := by
  refine kGroup_eq_one_of_eqOn_surface hg hD hf hX hu₀ ?_ hfix
  refine (injective_iff_map_eq_zero (fderiv ℝ f u₀)).2 fun v hv => ?_
  by_contra hne
  have := hpos v hne
  rw [hv, kMetric_zero] at this
  exact lt_irrefl _ this

/-! ## 4. Isometric embeddings agreeing on a space-like surface -/

namespace SingularChartStructure

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularKStructure κ M} {B : SingularKStructure κ N}

/-- **Two isomorphisms agreeing on a `C¹` space-like surface agree near each of its regular
points.** -/
theorem IsIso.eventuallyEq_of_eqOn_spacelikeC1 {ψ₁ ψ₂ : OpenPartialHomeomorph M N}
    (h₁ : A.IsIso B ψ₁) (h₂ : A.IsIso B ψ₂) {T : Set M} (hT : A.IsSpacelikeC1 T)
    (heq : ∀ y ∈ T, y ∈ ψ₁.source → y ∈ ψ₂.source → ψ₁ y = ψ₂ y) {x : M} (hxT : x ∈ T)
    (hx : x ∉ A.sing) (hx₁ : x ∈ ψ₁.source) (hx₂ : x ∈ ψ₂.source) :
    (ψ₁ : M → N) =ᶠ[𝓝 x] ψ₂ := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  have hy : ψ₁ x = ψ₂ x := heq x hxT hx₁ hx₂
  have hy₁ : ψ₁ x ∉ B.sing := fun h => hx ((h₁.1 x hx₁).1 h)
  obtain ⟨e', he', hxe'⟩ := B.exists_chart hy₁
  have hxe'₂ : ψ₂ x ∈ e'.source := hy ▸ hxe'
  obtain ⟨g₁, hg₁⟩ := h₁.2 x hx₁ hx e he hxe e' he' hxe'
  obtain ⟨g₂, hg₂⟩ := h₂.2 x hx₂ hx e he hxe e' he' hxe'₂
  have hc₁ : ∀ᶠ y in 𝓝 x, ψ₁ y ∈ e'.source :=
    (ψ₁.continuousAt hx₁).preimage_mem_nhds (e'.open_source.mem_nhds hxe')
  have hc₂ : ∀ᶠ y in 𝓝 x, ψ₂ y ∈ e'.source :=
    (ψ₂.continuousAt hx₂).preimage_mem_nhds (e'.open_source.mem_nhds hxe'₂)
  suffices hg : g₁ = g₂ by
    filter_upwards [hg₁, hg₂, hc₁, hc₂] with y h1 h2 h3 h4
    exact e'.injOn h3 h4 (by rw [h1, h2, hg])
  -- the neighbourhood `W` of `x` where both readings hold
  have hW : {y | e' (ψ₁ y) = g₁ • e y} ∩ {y | e' (ψ₂ y) = g₂ • e y} ∩
      (ψ₁.source ∩ ψ₂.source) ∈ 𝓝 x :=
    inter_mem (inter_mem hg₁ hg₂)
      (inter_mem (ψ₁.open_source.mem_nhds hx₁) (ψ₂.open_source.mem_nhds hx₂))
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 hW
  obtain ⟨V, hV, hVe, D, hDo, f, hf, -, himg, hpos⟩ := hT x hxT e he hxe
  have hO : IsOpen (e '' (e.source ∩ W)) := e.isOpen_image_source_inter hWo
  obtain ⟨Ot, hOt, hOteq⟩ := isOpen_induced_iff.1 hO
  have hOt_iff : ∀ y ∈ e.source, ((e y : KAmb 2) ∈ Ot ↔ y ∈ W) := fun y hy => by
    constructor
    · intro hyO
      have : e y ∈ Subtype.val ⁻¹' Ot := hyO
      rw [hOteq] at this
      obtain ⟨y₀, ⟨hy₀s, hy₀W⟩, hy₀e⟩ := this
      rw [e.injOn hy₀s hy hy₀e] at hy₀W
      exact hy₀W
    · intro hyW
      have : e y ∈ e '' (e.source ∩ W) := ⟨y, ⟨hy, hyW⟩, rfl⟩
      rw [← hOteq] at this
      exact this
  have hfmem : ∀ u ∈ D, ∃ y ∈ T ∩ V, (e y : KAmb 2) = f u := fun u hu => by
    have : f u ∈ f '' D := ⟨u, hu, rfl⟩
    rw [himg] at this
    obtain ⟨y, hy, hye⟩ := this
    exact ⟨y, hy, hye⟩
  set D₁ := D ∩ f ⁻¹' Ot
  have hD₁ : IsOpen D₁ := hf.continuousOn.isOpen_inter_preimage hDo hOt
  have hxV : x ∈ V := mem_of_mem_nhds hV
  obtain ⟨u₀, hu₀D, hu₀⟩ : ∃ u₀ ∈ D, f u₀ = (e x : KAmb 2) := by
    have : (e x : KAmb 2) ∈ (fun y => ((e y : kModel κ 2) : KAmb 2)) '' (T ∩ V) :=
      ⟨x, ⟨hxT, hxV⟩, rfl⟩
    rw [← himg] at this
    exact this
  have hu₀D₁ : u₀ ∈ D₁ := ⟨hu₀D, by show f u₀ ∈ Ot; rw [hu₀]; exact (hOt_iff x hxe).2 hxW⟩
  set h : kGroup κ 2 := g₂⁻¹ * g₁
  have hfix : ∀ u ∈ D₁, (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (f u) = f u := by
    rintro u ⟨huD, huO⟩
    obtain ⟨y, ⟨hyT, hyV⟩, hye⟩ := hfmem u huD
    have hyW : y ∈ W := (hOt_iff y (hVe hyV)).1 (by rw [hye]; exact huO)
    have h12 : g₁ • e y = g₂ • e y := by
      rw [← (hWsub hyW).1.1, ← (hWsub hyW).1.2, heq y hyT (hWsub hyW).2.1 (hWsub hyW).2.2]
    have h12' : (g₁ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (f u) = (g₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (f u) := by
      rw [← hye]; exact congrArg Subtype.val h12
    show (g₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2).symm ((g₁ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (f u)) = f u
    rw [h12', LinearEquiv.symm_apply_apply]
  have hone := kGroup_eq_one_of_eqOn_spacelike h.2 hD₁
    ((hf.differentiableOn one_ne_zero).mono inter_subset_left)
    (fun u hu => by
      obtain ⟨y, -, hye⟩ := hfmem u hu.1
      rw [← hye]; exact (e y).2)
    hu₀D₁ (hpos u₀ hu₀D) hfix
  have : h = 1 := Subtype.ext hone
  exact (inv_mul_eq_one.1 this).symm

/-- **Two isometric embeddings agreeing on a `C¹` space-like surface `T` agree near each regular
point of `T`.** -/
theorem IsIsometricEmbedding.eventuallyEq_of_eqOn_spacelikeC1 {i₁ i₂ : M → N}
    (h₁ : A.IsIsometricEmbedding B i₁) (h₂ : A.IsIsometricEmbedding B i₂) {T : Set M}
    (hT : A.IsSpacelikeC1 T) (heq : EqOn i₁ i₂ T) {x : M} (hxT : x ∈ T) (hx : x ∉ A.sing) :
    i₁ =ᶠ[𝓝 x] i₂ := by
  obtain ⟨ψ₁, hs₁, rfl, hI₁⟩ := h₁
  obtain ⟨ψ₂, hs₂, rfl, hI₂⟩ := h₂
  exact hI₁.eventuallyEq_of_eqOn_spacelikeC1 hI₂ hT (fun y hy _ _ => heq hy) hxT hx
    (hs₁ ▸ mem_univ x) (hs₂ ▸ mem_univ x)

end SingularChartStructure

/-! ## 5. Instances -/

/-- **Instance of `kGroup_eq_one_of_fixes_pair`, every κ**: `p₀`, `(0, (0, e₀))`, `(0, (0, e₁))`. -/
theorem surfaceRigidity_pair_instance (κ : ℝ) :
    kBase 2 ∈ kModel κ 2 ∧
      kPolar κ (kBase 2) ((0 : ℝ), ((0 : ℝ), (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))) = 0 ∧
      kPolar κ (kBase 2) ((0 : ℝ), ((0 : ℝ), (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))) = 0 ∧
      LinearIndependent ℝ ![((0 : ℝ), ((0 : ℝ), (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))),
        ((0 : ℝ), ((0 : ℝ), (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))))] := by
  refine ⟨kBase_mem κ, by simp [kPolar, kBase, Causal.Flat.minkB],
    by simp [kPolar, kBase, Causal.Flat.minkB], ?_⟩
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun v : KAmb 2 => v.2.2 0) hst
  have h1 := congrArg (fun v : KAmb 2 => v.2.2 1) hst
  simp at h0 h1
  exact ⟨h0, h1⟩

/-- **Instance of `kGroup_eq_one_of_eqOn_spacelike`, κ = 0**: the slice `u ↦ (1, (0, u))` of the
sheet `x₀ = 1`, on `D = ℝ²`. -/
theorem surfaceRigidity_sheet_instance :
    DifferentiableOn ℝ (fun u : EuclideanSpace ℝ (Fin 2) => ((1 : ℝ), ((0 : ℝ), u))) univ ∧
      (∀ u ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
        ((1 : ℝ), ((0 : ℝ), u)) ∈ kModel 0 2) ∧
      ∀ u₀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
        0 < kMetric 0 (fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 2) => ((1 : ℝ), ((0 : ℝ), u))) u₀ v) := by
  have hf : ∀ u, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) => ((1 : ℝ), ((0 : ℝ), u)))
      (((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).prod
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) u := fun u =>
    (hasFDerivAt_const 1 u).prodMk ((hasFDerivAt_const 0 u).prodMk (hasFDerivAt_id u))
  refine ⟨fun u _ => (hf u).differentiableAt.differentiableWithinAt, fun u _ => ?_,
    fun u₀ v hv => ?_⟩
  · show kForm 0 ((1 : ℝ), ((0 : ℝ), u)) = 1
    simp [kForm]
  · rw [(hf u₀).fderiv]
    simp [kMetric, Causal.Flat.minkQ, hv]

/-- **Instance of the corollary, κ = 0**: the identity of `sheetStructure`, twice, on the slice
`t = 0`. -/
theorem surfaceRigidity_embedding_instance :
    sheetStructure.IsIsometricEmbedding sheetStructure (id : Causal.Minkowski 2 → _) ∧
      sheetStructure.IsSpacelikeC1 ({p : Causal.Minkowski 2 | p.1 = 0} ∩ sheetStructure.singᶜ) ∧
      (0 : Causal.Minkowski 2) ∈ {p : Causal.Minkowski 2 | p.1 = 0} ∩ sheetStructure.singᶜ :=
  ⟨sheetStructure_isIsometricEmbedding_id, sheetStructure_isSpacelikeC1_slice,
    ⟨rfl, fun h => h⟩⟩

/-- **Negative instance: a fixed set of rank one does not suffice.** The rotation by `π` in the
spatial plane, `diag(1, 1, −1, −1)`, is a non-trivial element of `kGroup 0 2` fixing pointwise the
time-like geodesic `t ↦ (1, (t, 0))` of `X_0`. -/
theorem exists_kGroup_ne_one_fix_timelike_line :
    ∃ g ∈ kGroup 0 2, g ≠ 1 ∧ ∀ t : ℝ,
      ((1 : ℝ), (t, (0 : EuclideanSpace ℝ (Fin 2)))) ∈ kModel 0 2 ∧
        g ((1 : ℝ), (t, (0 : EuclideanSpace ℝ (Fin 2)))) = ((1 : ℝ), (t, 0)) := by
  have hR : LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2)) ∈
      SpecialOrth (EuclideanSpace ℝ (Fin 2)) := by
    show LinearMap.det ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1
    have : ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).toLinearEquiv :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = (-1 : ℝ) • LinearMap.id :=
      LinearMap.ext fun v => by simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  set A : Causal.Flat.lorentz 2 := HS.rot ⟨_, hR⟩
  refine ⟨kLin (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2), kLin_mem_kGroup 0 A.2, ?_,
    fun t => ⟨by show kForm 0 _ = 1; simp [kForm], ?_⟩⟩
  · intro h
    have := congrArg (fun g : KAmb 2 ≃ₗ[ℝ] KAmb 2 =>
      (g ((0 : ℝ), ((0 : ℝ), (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))))).2.2 0) h
    simp [A, HS.rot_apply] at this
    norm_num at this
  · simp [A, HS.rot_apply]

end GX
