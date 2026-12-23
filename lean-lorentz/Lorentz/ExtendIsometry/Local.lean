import Lorentz.ExtendIsometry.Geodesics
import Lorentz.ConvexCausality
import Lorentz.GloballyHyperbolic
import Causal.SbierskiProp37

/-!
# The local extension `ψ̂ = exp ∘ dψ ∘ exp⁻¹` at a corresponding boundary point

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3). No label is marked. This is the proof of
Sbierski 1309.7591, Lemma 3.8 (`Maximal_GHD2.tex:590–611`), at one point.

`TimeOrientation.exists_extension_of_lt`: `U ⊆ N` and `V = ψ(U) ⊆ M` open and causally convex, `ψ` a morphism on
`U` matching `≤` and `≪` (`Causal.CBG.IsCorrPair`), `N` and `M` globally hyperbolic, `p ∈ closure U` with a
corresponding point `q`, and one point of `U` in `I⁻(p)`. Then a C^m diffeomorphism `φ` of a neighbourhood
of `p` onto an open set of `M` has `φ p = q` and `φ = ψ` in `U`.

The proof, with the base point `x₀ = γ(-ε) ∈ U` of the paper:

1. `V₀ ∋ p` and `V' ∋ q` convex, `N' ⊆ V'` a causally convex neighbourhood of `q` (strong causality).
2. A geodesic of `V₀` from a point of `U` to `p` stays in `U` before `p`; its image tends to `q`, by Prop 3.7
   (i) ⇒ (ii) from ladder properties (`IsCorrPair.tendsto_comp_of_chronalCurveOn_ladder`). `x₀` is one of its
   points, with `ψ x₀ ∈ N'`.
3. The image of the geodesic from `x₀` to `p` is a geodesic of `V'`, and its velocity at `ψ x₀` is the one
   towards `q`: `dψ (exp⁻¹ p) = exp⁻¹ q`.
4. `φ = exp ∘ dψ ∘ exp⁻¹` near `p`, on the `z ∈ V₀` with `x₀ ≪_{V₀} z`. For `z ∈ U` the geodesic from `x₀` to `z` is
   causal, so it stays in the causally convex `U`, and `φ z = ψ z`.

Also `Metric.IsConvexNormal.eq_of_exp_mem`, `TimeOrientation.IsMorOn.reverse`.

## Hypothesis checklist

| paper | here |
|---|---|
| `U` a CGHD of `M` and `M'` | ⚠ weakened: `U`, `ψ(U)` causally convex; `Main.lean` has the CGHD |
| `p ∈ ∂U` | ⚠ weakened: `p ∈ closure U` |
| « a future directed timelike geodesic `γ : [-ε, 0) → U` ending at `p` » (`:593`) | ✓ carried by one `y ∈ U`, `y ≪ p` |
| smooth | ⚠ weakened: metrics C^n on C^{n+1} manifolds, `φ` C^m, `m + 1 ≤ n`; `ψ` C² |

## SCOPE (disclosed)

* The past side is `exists_extension` (`Global.lean`), by reversal of the time.
* The compactness of slabs `J⁺(S) ∩ J⁻(x)` is not used, here or below.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]

/-- **`v` is `w x (exp_x v)`** when the geodesic of initial velocity `v` stays in the convex set over
`[0, 1]`. -/
theorem Metric.IsConvexNormal.eq_of_exp_mem {g : Metric E N} [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 N]
    [T2Space N] {m : ℕ∞ω} {V : Set N} {w : ∀ x : N, N → TangentSpace 𝓘(ℝ, E) x}
    (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {x : N} {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) N) ∈ g.expDomain)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨x, t • v⟩ ∈ V) : (w x (g.exp ⟨x, v⟩) : E) = v := by
  obtain ⟨-, h1, h2⟩ := Metric.isGeodesicOn_exp_smul hg hv
  have h3 := h.velocity_eq _ h1 hV
  have h4 : (⟨g.exp ⟨x, (0 : ℝ) • v⟩, w (g.exp ⟨x, (0 : ℝ) • v⟩) (g.exp ⟨x, (1 : ℝ) • v⟩)⟩ :
      TangentBundle 𝓘(ℝ, E) N) = ⟨x, v⟩ := by rw [← h3]; exact h2
  have h5 : g.exp ⟨x, (0 : ℝ) • v⟩ = x := by rw [zero_smul]; exact (Metric.exp_zero hg x).2
  rw [h5, one_smul] at h4
  exact eq_of_heq (TotalSpace.mk.inj h4).2

namespace TimeOrientation

variable {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM}
  {l : ℕ∞ω} {U : Opens N} {ψ : N → M}

/-- A morphism is one for the reversed time orientations. -/
theorem IsMorOn.reverse (h : τN.IsMorOn τM l U ψ) : τN.reverse.IsMorOn τM.reverse l U ψ := by
  refine ⟨h.1, fun x hx ↦ ?_⟩
  change gM.form (ψ x) (-τM.field (ψ x)) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x : E →L[ℝ] E')
    (-τN.field x)) < 0
  have h1 : gM.form (ψ x) (τM.field (ψ x)) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x : E →L[ℝ] E')
    (τN.field x)) < 0 := h.2 x hx
  have key : ∀ (B : E' →L[ℝ] E' →L[ℝ] ℝ) (D : E →L[ℝ] E') (a : E') (b : E), B a (D b) < 0 →
      B (-a) (D (-b)) < 0 := fun B D a b hab ↦ by simpa using hab
  exact key _ _ _ _ h1

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N] [T2Space M]
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k N] [IsManifold 𝓘(ℝ, E') k M] (hgN : gN.IsCkMetric n)
  (hgM : gM.IsCkMetric n)
include hdim hm hmn hk hgN hgM

/-- **The local extension at a point `p` with a point of `U` in its past.** `φ` is a C^m diffeomorphism of an open
neighbourhood of `p` onto an open set, `φ p = q`, `φ = ψ` in `U`, and `φ = exp ∘ dψ ∘ exp⁻¹` with a base point
`x₀ ∈ U`. -/
theorem exists_extension_of_lt (hl : 2 ≤ l) (hψ : τN.IsMorOn τM l U ψ) {V : Opens M} {s : M → N}
    (hcorr : Causal.CBG.IsCorrPair τN.causality τM.causality U V ψ s)
    (hGN : τN.causality.GloballyHyperbolic) (hGM : τM.causality.GloballyHyperbolic)
    (hU : τN.causality.CausallyConvexIn (U : Set N) ⊤)
    (hV : τM.causality.CausallyConvexIn (V : Set M) ⊤) {p y : N} {q : M}
    (hp : p ∈ closure (U : Set N)) (hc : Causal.CBG.Corresponds (U : Set N) ψ p q) (hy : y ∈ U)
    (hyp : τN.causality.lt ⊤ y p) :
    ∃ φ : OpenPartialHomeomorph N M, p ∈ φ.source ∧ φ p = q ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m φ φ.source ∧ ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m φ.symm φ.target ∧
      EqOn φ ψ (φ.source ∩ U) ∧
      ∃ x₀ ∈ U, ∀ z ∈ φ.source, ∃ v : TangentSpace 𝓘(ℝ, E) x₀,
        (⟨x₀, v⟩ : TangentBundle 𝓘(ℝ, E) N) ∈ gN.expDomain ∧ gN.exp ⟨x₀, v⟩ = z ∧
        (⟨ψ x₀, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x₀ v⟩ : TangentBundle 𝓘(ℝ, E') M) ∈ gM.expDomain ∧
        φ z = gM.exp ⟨ψ x₀, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x₀ v⟩ := by
  have hm1 : (1 : ℕ∞ω) ≤ m := by
    exact_mod_cast Order.one_le_iff_ne_zero.2 hm
  have hn2 : 2 ≤ n := by
    refine le_trans ?_ hmn
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num]
    exact add_le_add_left hm1 1
  have hk3 : 3 ≤ k := by
    refine le_trans ?_ hk
    rw [show (3 : ℕ∞ω) = 2 + 1 by norm_num]
    exact add_le_add_left hn2 1
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le hk3
  haveI : IsManifold 𝓘(ℝ, E') 3 M := .of_le hk3
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by norm_num) hl).ne'
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hgN2 := hgN.of_le hn2
  have hgM2 := hgM.of_le hn2
  have hTN := τN.causality_tarentin
  have hTM := τM.causality_tarentin
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 3) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E') 2 M := .of_le (n := 3) (by norm_num)
  have hPN : τN.causality.PushUp := (Metric.IsCkMetric.causality_pushUp τN (by norm_num) hgN2).2.1
  have hPM : τM.causality.PushUp := (Metric.IsCkMetric.causality_pushUp τM (by norm_num) hgM2).2.1
  have hψ2 := hψ.1
  have hSCM : τM.causality.StronglyCausal := stronglyCausal_of_globallyHyperbolic hGM
  -- `z ∈ U` when `a ≤ z ≪ p` for some `a ∈ U`
  have hmemU : ∀ a ∈ U, ∀ z, τN.causality.le ⊤ a z → τN.causality.lt ⊤ z p → z ∈ U :=
    fun a ha z h1 h2 ↦ Causal.Causality.mem_of_le_of_lt_of_mem_closure hU ha h1 h2 hp
  -- a convex neighbourhood `V'` of `q`, and `N' ⊆ V'` causally convex
  obtain ⟨V', -, hqV', -, w', hw'⟩ := Metric.exists_isConvexNormal hm hmn hk hgM
    (x₀ := q) univ_mem
  obtain ⟨N', hN', hN'V, hN'c⟩ := hSCM q V' (hw'.isOpen.mem_nhds hqV')
  have hqN' : q ∈ N' := mem_of_mem_nhds hN'
  -- a convex neighbourhood `V₀` of `p`
  obtain ⟨V₁, -, hpV₁, -, w, hw₁⟩ := Metric.exists_isConvexNormal hm hmn hk hgN
    (x₀ := p) univ_mem
  let V₀ : Opens N := ⟨V₁, hw₁.isOpen⟩
  have hw : gN.IsConvexNormal m (V₀ : Set N) w := hw₁
  have hpV : p ∈ V₀ := hpV₁
  -- geodesics of `V₀` to `p` from a point of `U`
  have key : ∀ a ∈ U, τN.causality.lt V₀ a p →
      (∀ t ∈ Ico (0 : ℝ) 1, gN.exp ⟨a, t • w a p⟩ ∈ U) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, τN.causality.lt V₀ (gN.exp ⟨a, t • w a p⟩) p) ∧
      Tendsto (fun t : ℝ ↦ ψ (gN.exp ⟨a, t • w a p⟩)) (𝓝[<] 1) (𝓝 q) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, τM.causality.lt ⊤ (ψ (gN.exp ⟨a, t • w a p⟩)) q := by
    intro a ha hap
    set c : ℝ → N := fun t ↦ gN.exp ⟨a, t • w a p⟩ with hcdef
    have h1 : τN.causality.ChronalCurveOn V₀ c 0 1 := hw.chronalCurveOn_of_lt hm0 hgN2 hap
    obtain ⟨-, h2, h3⟩ := hw.isGeodesicOn hgN2 (τN.causality.lt_mem_left hap) hpV
    have h2 : c 0 = a := h2
    have h3 : c 1 = p := h3
    have h4 : ∀ t ∈ Ico (0 : ℝ) 1, τN.causality.lt V₀ (c t) p := fun t ht ↦ by
      have := h1.lt_of_lt ht.1 ht.2 le_rfl
      rwa [h3] at this
    have h5 : ∀ t ∈ Ico (0 : ℝ) 1, c t ∈ U := fun t ht ↦ by
      refine hmemU a ha _ ?_ (τN.causality.lt_mono le_top (h4 t ht))
      have := h1.causalCurveOn.le_of_le le_rfl ht.1 ht.2.le
      rw [h2] at this
      exact τN.causality.le_mono le_top this
    have h6 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, τN.causality.ChronalCurveOn U c t t' :=
      fun t ht t' ht' ↦ Causal.CurveOn.restrict
        (Causal.CurveOn.mono_opens τN.causality.isRelFamily_lt h1 le_top) ht.1.le ht'.2.le le_top
        fun r hr ↦ h5 r ⟨ht.1.le.trans hr.1, hr.2.trans_lt ht'.2⟩
    have h7 : Tendsto c (𝓝[<] 1) (𝓝 p) := by
      have h8 := Causal.CurveOn.continuousOn τN.causality.isRelFamily_lt h1 1 ⟨zero_le_one, le_rfl⟩
      rw [ContinuousWithinAt, h3] at h8
      refine h8.mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using ⟨ht.1.le, ht.2.le⟩
    refine ⟨h5, h4, hcorr.tendsto_comp_of_chronalCurveOn_ladder hPN hGN hTN hPM hGM hTM
      τM.causality_causallyArcConnected hV hc zero_lt_one h6 h7, fun t ht ↦ ?_⟩
    exact hcorr.lt_of_tendsto_of_chain hPN (fun x _ ↦ hGN.isClosed_Jplus_singleton hTN x) hPM
      (fun x _ ↦ hGM.isClosed_Jplus_singleton hTM x) hc (fun s hs ↦ h5 s ⟨hs.1.le, hs.2⟩)
      (fun s hs s' hs' hss' ↦ τN.causality.lt_mono le_top (h1.lt_of_lt hs.1.le hss' hs'.2.le)) h7 ht
  -- the base point `x₀`
  obtain ⟨x₀, hx₀U, hx₀p, hx₀N⟩ : ∃ x₀ ∈ U, τN.causality.lt V₀ x₀ p ∧ ψ x₀ ∈ N' := by
    let W₀ : Opens N := V₀ ⊓ ⟨τN.causality.Iplus ⊤ {y}, Causal.Causality.isOpen_Iplus⟩
    have hpW : p ∈ W₀ := ⟨hpV, by simpa using hyp⟩
    obtain ⟨a, haW, hap⟩ := τN.causality_chronalPastNeighbours W₀ p hpW
    have hya : τN.causality.lt ⊤ y a := by
      have : a ∈ τN.causality.Iplus ⊤ {y} := haW.2
      simpa using this
    have haU : a ∈ U := hmemU y hy a (τN.causality.le_of_lt hya) (τN.causality.lt_mono le_top hap)
    obtain ⟨h1, h2, h3, -⟩ := key a haU (τN.causality.lt_mono inf_le_left hap)
    obtain ⟨t, ht, ht'⟩ := ((h3.eventually hN').and (Ioo_mem_nhdsLT zero_lt_one)).exists
    exact ⟨_, h1 t ⟨ht'.1.le, ht'.2⟩, h2 t ⟨ht'.1.le, ht'.2⟩, ht⟩
  have hx₀V : x₀ ∈ V₀ := τN.causality.lt_mem_left hx₀p
  have hx₀V' : ψ x₀ ∈ V' := hN'V hx₀N
  obtain ⟨hU₀, -, hlim, hlt⟩ := key x₀ hx₀U hx₀p
  -- the differential of `ψ` at `x₀`
  let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x₀
  have hA : Injective (A : E →ₗ[ℝ] E') := hψ2.mfderiv_injective hx₀U
  let L : E ≃L[ℝ] E' :=
    (LinearEquiv.ofInjectiveOfFinrankEq (A : E →ₗ[ℝ] E') hA hdim).toContinuousLinearEquiv
  have hLA : ∀ v, L v = A v := fun v ↦ rfl
  -- `dψ` maps the velocity towards `p` to the velocity towards `q`
  have hmemV' : ∀ t ∈ Ico (0 : ℝ) 1, ψ (gN.exp ⟨x₀, t • w x₀ p⟩) ∈ V' := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [zero_smul, (Metric.exp_zero hgN2 x₀).2]; exact hx₀V'
    · refine hN'V (hN'c.2 _ hx₀N _ hqN' (Causal.Causality.mem_diamond.2
        ⟨?_, τM.causality.le_of_lt (hlt t ⟨h0, ht.2⟩)⟩))
      have h1 := (hw.chronalCurveOn_of_lt hm0 hgN2 hx₀p).causalCurveOn.le_of_le le_rfl ht.1 ht.2.le
      rw [(hw.isGeodesicOn hgN2 hx₀V hpV).2.1] at h1
      exact (hcorr.le_iff _ hx₀U _ (hU₀ t ht)).1 (τN.causality.le_mono le_top h1)
  have hsmul : ∀ t ∈ Ico (0 : ℝ) 1,
      (w' (ψ x₀) (ψ (gN.exp ⟨x₀, t • w x₀ p⟩)) : E') = t • L (w x₀ p) := by
    intro t ht
    have h0 := (hw.exp_eq x₀ hx₀V p hpV).1
    have h1 := Metric.smul_mem_expDomain hgN2 h0 ⟨ht.1, ht.2.le⟩
    have h2 : ∀ r ∈ Icc (0 : ℝ) 1, r * t ∈ Ico (0 : ℝ) 1 := fun r hr ↦
      ⟨mul_nonneg hr.1 ht.1, by nlinarith [hr.1, hr.2, ht.1, ht.2]⟩
    have h3 : ∀ r ∈ Icc (0 : ℝ) 1, gN.exp ⟨x₀, r • t • w x₀ p⟩ ∈ U := fun r hr ↦ by
      rw [smul_smul]; exact hU₀ _ (h2 r hr)
    have h4 := hψ2.exp_mfderiv hdim hl hgN2 hgM2 h1 h3
    have h5 := hw'.eq_of_exp_mem hgM2 (x := ψ x₀)
      (v := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ x₀ (t • w x₀ p)) h4.1 fun r hr ↦ by
        have h6 := (hψ2.exp_mfderiv hdim hl hgN2 hgM2
          (Metric.smul_mem_expDomain hgN2 h1 hr) fun r' hr' ↦ by
            rw [smul_smul, smul_smul]
            exact hU₀ _ (by
              have h7 := h2 (r' * r) ⟨mul_nonneg hr'.1 hr.1, by nlinarith [hr.1, hr.2, hr'.1, hr'.2]⟩
              rwa [mul_assoc] at h7 ⊢)).2
        rw [map_smul] at h6
        rw [h6, smul_smul]
        exact hmemV' _ (h2 r hr)
    rw [h4.2] at h5
    rw [h5]
    exact (hLA _).symm.trans (L.map_smul t (w x₀ p))
  have hvel : L (w x₀ p) = (w' (ψ x₀) q : E') := by
    have h1 : ContinuousWithinAt (fun z ↦ (w' (ψ x₀) z : E')) V' q :=
      (hw'.contMDiffOn_right hx₀V').continuousOn q hqV'
    have h2 : Tendsto (fun t : ℝ ↦ (w' (ψ x₀) (ψ (gN.exp ⟨x₀, t • w x₀ p⟩)) : E')) (𝓝[<] 1)
        (𝓝 (w' (ψ x₀) q)) := by
      refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht using hmemV' t ⟨ht.1.le, ht.2⟩
    have h3 : Tendsto (fun t : ℝ ↦ t • L (w x₀ p)) (𝓝[<] 1) (𝓝 ((1 : ℝ) • L (w x₀ p))) :=
      ((continuous_id.smul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_smul] at h3
    refine tendsto_nhds_unique (h3.congr' ?_) h2
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact (hsmul t ⟨ht.1.le, ht.2⟩).symm
  -- the extension
  obtain ⟨Φ, hΦ0, hΦs, hΦe, hΦd, hΦV, hΦw, hΦc, hΦc'⟩ := hw.exists_normal x₀ hx₀V
  obtain ⟨Φ', hΦ0', hΦs', hΦe', hΦd', hΦV', hΦw', hΦcM, hΦcM'⟩ := hw'.exists_normal (ψ x₀) hx₀V'
  let φ₀ : OpenPartialHomeomorph N M :=
    (Φ.symm.trans L.toHomeomorph.toOpenPartialHomeomorph).trans Φ'
  let O : Opens N := V₀ ⊓ ⟨{z | τN.causality.lt V₀ x₀ z}, τN.isOpen_lt_right V₀ x₀⟩
  let φ : OpenPartialHomeomorph N M := φ₀.restrOpen O O.isOpen
  have hφs : ∀ z ∈ φ.source, z ∈ V₀ ∧ τN.causality.lt V₀ x₀ z ∧ L (w x₀ z) ∈ Φ'.source := by
    intro z hz
    have h1 : z ∈ φ₀.source ∩ O := by simpa [φ] using hz
    obtain ⟨h2, h3, h4⟩ := h1
    have h5 : L (Φ.symm z) ∈ Φ'.source := by
      have := h2
      simp only [φ₀, OpenPartialHomeomorph.trans_source] at this
      exact this.2
    rw [hΦw z h3] at h5
    exact ⟨h3, h4, h5⟩
  have hφa : ∀ z ∈ V₀, φ z = Φ' (L (w x₀ z)) := fun z hz ↦ by
    change Φ' (L (Φ.symm z)) = _
    rw [hΦw z hz]
  have hqs : L (w x₀ p) ∈ Φ'.source := by
    rw [hvel, ← hΦw' q hqV']; exact Φ'.map_target (hΦV' hqV')
  have hex : ∀ z ∈ φ.source, (⟨ψ x₀, L (w x₀ z)⟩ : TangentBundle 𝓘(ℝ, E') M) ∈ gM.expDomain ∧
      φ z = gM.exp ⟨ψ x₀, L (w x₀ z)⟩ := fun z hz ↦ by
    obtain ⟨h1, -, h2⟩ := hφs z hz
    exact ⟨hΦd' _ h2, (hφa z h1).trans (hΦe' h2).symm⟩
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, x₀, hx₀U, fun z hz ↦ ⟨w x₀ z, (hw.exp_eq x₀ hx₀V z (hφs z hz).1).1,
    (hw.exp_eq x₀ hx₀V z (hφs z hz).1).2, hex z hz⟩⟩
  · have h1 : p ∈ φ₀.source := by
      simp only [φ₀, OpenPartialHomeomorph.trans_source]
      refine ⟨⟨hΦV hpV, trivial⟩, ?_⟩
      change L (Φ.symm p) ∈ Φ'.source
      rw [hΦw p hpV]; exact hqs
    have h2 : p ∈ φ₀.source ∩ O := ⟨h1, hpV, hx₀p⟩
    simpa [φ] using h2
  · rw [hφa p hpV, hvel, ← hΦw' q hqV', Φ'.right_inv (hΦV' hqV')]
  · have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') m (fun z ↦ L (Φ.symm z)) φ.source :=
      L.contDiff.contMDiff.comp_contMDiffOn (hΦc'.mono fun z hz ↦ hΦV (hφs z hz).1)
    exact hΦcM.comp h1 fun z hz ↦ by
      change L (Φ.symm z) ∈ Φ'.source
      rw [hΦw z (hφs z hz).1]; exact (hφs z hz).2.2
  · have h1 : ∀ z ∈ φ.target, z ∈ Φ'.target ∧ L.symm (Φ'.symm z) ∈ Φ.source := by
      intro z hz
      have h2 := φ.map_target hz
      have h3 : φ (φ.symm z) = z := φ.right_inv hz
      have h4 := hφs _ h2
      rw [hφa _ h4.1] at h3
      refine ⟨h3 ▸ Φ'.map_source h4.2.2, ?_⟩
      rw [← h3, Φ'.left_inv h4.2.2, L.symm_apply_apply, ← hΦw _ h4.1]
      exact Φ.map_target (hΦV h4.1)
    have h2 : ContMDiffOn 𝓘(ℝ, E') 𝓘(ℝ, E) m (fun z ↦ L.symm (Φ'.symm z)) φ.target :=
      L.symm.contDiff.contMDiff.comp_contMDiffOn (hΦcM'.mono fun z hz ↦ (h1 z hz).1)
    exact hΦc.comp h2 fun z hz ↦ (h1 z hz).2
  · rintro z ⟨hz, hzU⟩
    obtain ⟨h1, h2, h3⟩ := hφs z hz
    have h4 := hw.chronalCurveOn_of_lt hm0 hgN2 h2
    obtain ⟨-, h5, h6⟩ := hw.isGeodesicOn hgN2 hx₀V h1
    have h7 : ∀ t ∈ Icc (0 : ℝ) 1, gN.exp ⟨x₀, t • w x₀ z⟩ ∈ U := fun t ht ↦ by
      refine hU.2 _ hx₀U _ hzU (Causal.Causality.mem_diamond.2 ⟨?_, ?_⟩)
      · have := h4.causalCurveOn.le_of_le le_rfl ht.1 ht.2
        rw [h5] at this
        exact τN.causality.le_mono le_top this
      · have := h4.causalCurveOn.le_of_le ht.1 ht.2 le_rfl
        rw [h6] at this
        exact τN.causality.le_mono le_top this
    have h8 := hψ2.exp_mfderiv hdim hl hgN2 hgM2 (hw.exp_eq x₀ hx₀V z h1).1 h7
    rw [(hex z hz).2]
    refine h8.2.trans ?_
    rw [(hw.exp_eq x₀ hx₀V z h1).2]

end TimeOrientation

end Lorentz
