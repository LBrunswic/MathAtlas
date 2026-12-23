import Lorentz.QuasilinearEquation
import Lorentz.VacuumRestart
import Lorentz.WaveUniqueness
import Causal.Ers464SecondCountable
import Lorentz.QuasilinearLocal.SliceFunction

/-!
# Local uniqueness near the initial hypersurface: the neighbourhoods `DS_p`

Programme target T-loc-quasilinear-local-development (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, proof of Prop 4.63, `:843`.

> The standard literature methods (see for example \cite{Sogge}) ensure that there is an open neighbourhood $DS_p \subseteq W_p$ of $S_p$ with the property that any two
> solutions, which are defined on $DS_p$ and attain the given initial data on $S_p$, agree, and such that $DS_p$ is globally hyperbolic with
> Cauchy hypersurface $S_p$.

* `WaveData.exists_slice_gradient`: near `p ∈ S` a smooth `f` with zero set `S` and gradient `-n` at `p`, `n` the future unit normal of `S`.
* `WaveData.exists_localDevelopment`: **`u₁`, `u₂` two solutions with the data on an open `L`; every `p ∈ S ∩ L` has an open neighbourhood
  `O ⊆ L` on which `u₁ = u₂`, globally hyperbolic for `g(u₁, du₁)` with Cauchy surface `S ∩ O`.**
* `WaveData.localUniqueness`: `Causal.Causality.LocalUniqueness (S ∩ L) L`, the PDE input `hloc` of lean-causal's ERS theorems and the field
  `localUniq` of `Causal.Causality.RestartsIn` (Theorem 4.75). `localUniqueness_inf`: the case `L = U₁ ∩ U₂ ⊇ S` (Prop 4.63).

## The proof

The two solutions have on `S` the same value and the same differential. `S = {f = 0}` near `p`, `f` smooth with timelike gradient, so
`UniqueNear g F` gives `u₁ = u₂` near `p`. In a chart whose first coordinate is `f`, the double cones `{Λ |f| + ‖k‖ < ρ}`
(`Lorentz.exists_doubleCone`) shrink to `p`, are globally hyperbolic, and `{f = 0}` is a Cauchy surface of them.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth | ⚠ weakened: C² |
| `F` smooth, `F(0, 0) = 0` | ⚠ not asked; through `UniqueNear g F` only |
| « standard literature methods » | `UniqueNear g F`: a theorem for `g` C¹ and `F` locally Lipschitz (`uniqueNear`) |
| `u₁`, `u₂` with the data | ✓ on `S ∩ L`; ⚠ weakened: `u₁` solves on `U₁ ⊇ L`, `u₂` on `L`; no global hyperbolicity of `U₁` or `U₂` |
| `S` connected | not used |

## SCOPE (disclosed)

* The paper takes one `DS_p` for all solutions. Here `O` depends on the two solutions, and it is globally hyperbolic for `g(u₁, du₁)`, which is
  `g(u₂, du₂)` on `O`.
* `S ∩ O` is a Cauchy surface in ETT's sense (inextensible causal curves), which is more than the timelike one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-- An open subset of the spacetime `W ⊆ M` that is globally hyperbolic is so in the ambient reading. -/
theorem TimeOrientation.globallyHyperbolicOn_imageOpens {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {W : Opens M} {k : Metric E W} (σ : TimeOrientation k)
    {O : Opens W} (hO : σ.causality.GloballyHyperbolicOn O) :
    σ.ambientCausality.GloballyHyperbolicOn (Causal.imageOpens O) := by
  have e : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) (Causal.imageOpens O) = O := by
    ext x; exact Causal.val_mem_imageOpens
  have key : ∀ x y : W, σ.ambientCausality.le (Causal.imageOpens O) x y ↔ σ.causality.le O x y := fun x y ↦ by
    rw [σ.ambientCausality_le_iff (Causal.imageOpens_le O) x y, e]
  refine ⟨fun x y hxy hyx ↦ ?_, fun p q ↦ ?_⟩
  · obtain ⟨x, -, rfl⟩ := σ.ambientCausality.le_mem_left hxy
    obtain ⟨y, -, rfl⟩ := σ.ambientCausality.le_mem_right hxy
    exact congrArg Subtype.val (hO.1 ((key x y).1 hxy) ((key y x).1 hyx))
  · by_cases hpq : p ∈ Causal.imageOpens O ∧ q ∈ Causal.imageOpens O
    · obtain ⟨⟨p, -, rfl⟩, q, -, rfl⟩ := hpq
      convert (hO.2 p q).image continuous_subtype_val using 1
      ext z
      rw [Causal.Causality.mem_diamond]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨z, -, rfl⟩ := σ.ambientCausality.le_mem_right h1
        exact ⟨z, Causal.Causality.mem_diamond.2 ⟨(key p z).1 h1, (key z q).1 h2⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
        exact ⟨(key p z).2 h1, (key z q).2 h2⟩
    · convert isCompact_empty (X := M) using 1
      refine eq_empty_of_forall_notMem fun z hz ↦ hpq ?_
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
      exact ⟨σ.ambientCausality.le_mem_left h1, σ.ambientCausality.le_mem_right h2⟩

namespace Quasilinear

namespace WaveData

universe u v w

private theorem natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] (D : WaveData g K Sig)
  {u₁ u₂ : V → ℝ} {U₁ L : Opens V}

/-- **A local equation of `S` with timelike gradient**: near `D.emb p` a smooth `f` with zero set `S`; at `D.emb p` the gradient of `f` for `g(u₁, du₁)`
is `-n`, `n` timelike and future-directed. -/
theorem exists_slice_gradient {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁)) (hLU : L ≤ U₁)
    (hd₁ : D.HasData L u₁) {p : Sig} (hp : D.emb p ∈ L) :
    ∃ (W : Opens V) (f : V → ℝ) (n : V), D.emb p ∈ W ∧ ContDiffOn ℝ ∞ f W ∧ (∀ x ∈ W, f x = 0 ↔ x ∈ D.surface) ∧
      σ₁.IsFutureTimelike (x := ⟨D.emb p, hLU hp⟩) n ∧ field g u₁ (D.emb p) (-n) = fderiv ℝ f (D.emb p) := by
  set q := D.emb p with hq
  set B := field g u₁ q with hB
  have hBL : IsLorentzForm B := h₁.lorentz q (hLU hp)
  have hBd : B = g (D.val p) (D.form p) := by rw [hB, field, (hd₁ p hp).1, (hd₁ p hp).2]
  let A : K →L[ℝ] V := diffAt V K D.emb p
  have hApos : ∀ X, X ≠ 0 → 0 < B (A X) (A X) := fun X hX ↦ by rw [hBd]; exact D.spacelike p X hX
  have hAinj : Function.Injective A := (injective_iff_map_eq_zero _).2 fun X hX ↦ by
    by_contra h0
    have := hApos X h0
    rw [hX] at this
    simp at this
  let H : Submodule ℝ V := LinearMap.range (A : K →ₗ[ℝ] V)
  have hH : finrank ℝ H + 1 = finrank ℝ V := finrank_range_add_one D.finrank_add_one hAinj
  have hHpos : ∀ h ∈ H, h ≠ 0 → 0 < B h h := by
    rintro _ ⟨X, rfl⟩ h0
    exact hApos X fun h ↦ h0 (by rw [h, map_zero])
  let T : V := σ₁.field ⟨q, hLU hp⟩
  have hT : B T T < 0 := σ₁.timelike ⟨q, hLU hp⟩
  obtain ⟨n, hn, -⟩ := hBL.existsUnique_isFutureUnitNormal hT hH hHpos
  have hnH : n ∉ H := fun h ↦ by
    have h1 := hn.orthogonal n h
    rw [hn.val_self] at h1
    norm_num at h1
  obtain ⟨W, f, hpW, hf, hf0, hfH, hfn⟩ := exists_slice_function (m := ∞) D.isEmbedding (by simp) D.contMDiff_emb
    D.finrank_add_one p hAinj hnH
  refine ⟨W, f, n, hpW, hf, hf0, ⟨?_, hn.future⟩, ContinuousLinearMap.ext fun v ↦ ?_⟩
  · change B n n < 0
    rw [hn.val_self]; norm_num
  · obtain ⟨h, ⟨X, rfl⟩, a, rfl⟩ := exists_add_smul_of_finrank hH hnH v
    have h1 : B n (A X) = 0 := hn.orthogonal _ ⟨X, rfl⟩
    have h2 : fderiv ℝ f q (A X) = 0 := hfH X
    change B (-n) (A X + a • n) = fderiv ℝ f q (A X + a • n)
    rw [map_neg, neg_apply, map_add, map_add, map_smul, map_smul, h1, h2, hn.val_self, hfn, smul_eq_mul, smul_eq_mul]
    ring

variable (hU : UniqueNear g F) (hg : ContDiff ℝ 2 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
include hU hg

/-- **The neighbourhood `DS_p` of the proof of ERS Prop 4.63, for two solutions** (`ghd_02_19.tex:843`). `u₁` solves on `U₁`, `u₂` on `L ⊆ U₁`, and both
take the data on `S ∩ L`. Every point of `S ∩ L` has an open neighbourhood `O ⊆ L` on which `u₁ = u₂`, globally hyperbolic for `g(u₁, du₁)`
with Cauchy surface `S ∩ O`; `O` is connected. -/
theorem exists_localDevelopment {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    (hs₁ : IsSolution g F U₁ u₁) (hLU : L ≤ U₁) (hd₁ : D.HasData L u₁) (hs₂ : D.Solves F L u₂) {p : Sig} (hp : D.emb p ∈ L) :
    ∃ O : Opens V, D.emb p ∈ O ∧ O ≤ L ∧ EqOn u₁ u₂ O ∧ σ₁.ambientCausality.GloballyHyperbolicOn O ∧
      σ₁.ambientCausality.IsCauchySurfaceOn O (D.surface ∩ O) ∧ IsPreconnected (O : Set V) := by
  haveI := FiniteDimensional.proper ℝ V
  have hK : FiniteDimensional ℝ K := by
    refine .of_injective (diffAt V K D.emb p : K →ₗ[ℝ] V) ((injective_iff_map_eq_zero _).2 fun X hX ↦ ?_)
    by_contra h0
    have h1 : 0 < g (D.val p) (D.form p) (diffAt V K D.emb p X) (diffAt V K D.emb p X) := D.spacelike p X h0
    rw [show diffAt V K D.emb p X = 0 from hX] at h1
    simp at h1
  haveI : IsManifold 𝓘(ℝ, V) ∞ U₁ := inferInstance
  haveI : IsManifold 𝓘(ℝ, V) 3 U₁ := .of_le (n := ∞) (natCast_le_infty 3)
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hk : (metric h₁).IsCkMetric 2 := metric_isCkMetric h₁ hg (hs₁.contDiffOn.of_le (natCast_le_infty 3))
  obtain ⟨W, f, n, hpW, hf, hf0, hn, hgrad⟩ := D.exists_slice_gradient σ₁ hLU hd₁ hp
  set q := D.emb p with hq
  set x₀ : U₁ := ⟨q, hLU hp⟩ with hx₀
  have hntl : field g u₁ q (-n) (-n) < 0 := by
    have h1 : field g u₁ q n n < 0 := hn.1
    simpa using h1
  -- uniqueness near `q`
  have hloc : u₁ =ᶠ[𝓝 q] u₂ := hU (L ⊓ W) u₁ u₂ f (hs₁.mono (inf_le_left.trans hLU)) (hs₂.1.mono inf_le_left)
    (hf.mono fun x hx ↦ hx.2) (fun x hx hx0 ↦ by
      obtain ⟨r, rfl⟩ := (hf0 x hx.2).1 hx0
      exact ⟨(hd₁ r hx.1).1.trans (hs₂.2 r hx.1).1.symm, (hd₁ r hx.1).2.trans (hs₂.2 r hx.1).2.symm⟩)
    q ⟨hp, hpW⟩ ((hf0 q hpW).2 ⟨p, rfl⟩) ⟨-n, hntl, hgrad⟩
  -- the function on the manifold `U₁`
  let f' : U₁ → ℝ := fun y ↦ f y
  let W' : Opens U₁ := ⟨Subtype.val ⁻¹' (W : Set V), W.isOpen.preimage continuous_subtype_val⟩
  have hf' : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ f' W' := fun x hx ↦
    (contMDiffAt_subtype_iff.2 (hf.contDiffAt (W.isOpen.mem_nhds hx)).contMDiffAt).contMDiffWithinAt
  have hgr : (metric h₁).HasGradient f' x₀ (-n : V) :=
    (metric_hasGradient_iff h₁ x₀ ((hf.contDiffAt (W.isOpen.mem_nhds hpW)).differentiableAt hi) (-n)).2 hgrad
  have hn' : σ₁.IsFutureTimelike (x := x₀) (-(-n : V) : V) := by rw [neg_neg]; exact hn
  have hpos : ∀ v : TangentSpace 𝓘(ℝ, V) x₀, σ₁.IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f' x₀ v :=
    fun v hv ↦ σ₁.mfderiv_pos_of_gradient hn' hgr hv
  have hposN := σ₁.eventually_mfderiv_pos (((hf' x₀ hpW).contMDiffAt (W'.isOpen.mem_nhds hpW)).of_le (natCast_le_infty 1)) hpos
  -- a chart `(f, k)` of `U₁` centred at `q`
  obtain ⟨Θ₁, hΘ₁s, hΘ₁W, hΘ₁f, hΘ₁, -⟩ := exists_straightening (K := K) hi D.finrank_add_one 0 hf' (p := x₀) hpW
    (hgr.mfderiv_ne_zero hntl)
  have hr1 : (Θ₁ x₀).1 = 0 := by rw [hΘ₁f x₀ hΘ₁s, sub_zero]; exact (hf0 q hpW).2 ⟨p, rfl⟩
  let T : (ℝ × K) ≃ₜ (ℝ × K) := Homeomorph.addRight (-Θ₁ x₀)
  let Θ : OpenPartialHomeomorph U₁ (ℝ × K) := Θ₁.trans T.toOpenPartialHomeomorph
  have hΘs : Θ.source = Θ₁.source := by simp [Θ]
  have hΘa : ∀ x, Θ x = Θ₁ x - Θ₁ x₀ := fun x ↦ by simp [Θ, T, sub_eq_add_neg]
  have hΘf : ∀ x ∈ Θ.source, (Θ x).1 = f' x := fun x hx ↦ by
    rw [hΘa, Prod.fst_sub, hr1, sub_zero, hΘ₁f x (hΘs ▸ hx), sub_zero]
  have hx₀Θ : x₀ ∈ Θ.source := hΘs ▸ hΘ₁s
  have hΘ₀ : Θ x₀ = 0 := by rw [hΘa, sub_self]
  have hΘc : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, ℝ × K) ∞ Θ Θ.source := by
    rw [hΘs]
    have h1 : ContDiff ℝ ∞ fun p : ℝ × K ↦ p - Θ₁ x₀ := contDiff_id.sub contDiff_const
    exact (h1.contMDiff.comp_contMDiffOn hΘ₁).congr fun x _ ↦ hΘa x
  have hdt : ∀ v : V, (chartDeriv V Θ x₀ v).1 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f' x₀ v := fun v ↦ by
    have h1 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun x ↦ (Θ x).1) x₀
        ((ContinuousLinearMap.fst ℝ ℝ K).comp (chartDeriv V Θ x₀)) :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := Θ x₀)).hasMFDerivAt.comp x₀
        (((hΘc x₀ hx₀Θ).contMDiffAt (Θ.open_source.mem_nhds hx₀Θ)).mdifferentiableAt hi).hasMFDerivAt
    have h2 : f' =ᶠ[𝓝 x₀] fun x ↦ (Θ x).1 := by
      filter_upwards [Θ.open_source.mem_nhds hx₀Θ] with x hx using (hΘf x hx).symm
    rw [(h1.congr_of_eventuallyEq h2).mfderiv]
    rfl
  -- the double cone
  have hN : {x : U₁ | (x : V) ∈ L ∧ u₁ x = u₂ x} ∩ {x | ∀ v : TangentSpace 𝓘(ℝ, V) x, σ₁.IsFutureCausal v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f' x v} ∈ 𝓝 x₀ :=
    inter_mem ((continuous_subtype_val.continuousAt (x := x₀)).preimage_mem_nhds
      (inter_mem (L.isOpen.mem_nhds hp) hloc : {x : V | x ∈ L ∧ u₁ x = u₂ x} ∈ 𝓝 q)) hposN
  obtain ⟨Λ, hΛ, h2⟩ := exists_doubleCone σ₁ hk hx₀Θ hΘ₀ (hΘc.of_le (natCast_le_infty 1))
    (fun v hv ↦ by rw [hdt]; exact hpos v hv) hN
  obtain ⟨ρ, hρ, h3⟩ := h2 Λ le_rfl
  obtain ⟨hCN, hCT, hCG, hCC⟩ := h3 ρ hρ le_rfl
  set C := doubleCone Θ Λ ρ with hC
  have hCs : ∀ x ∈ C, x ∈ Θ.source := fun x hx ↦ hx.1
  have hCW : ∀ x ∈ C, x.1 ∈ W := fun x hx ↦ hΘ₁W (hΘs ▸ hCs x hx)
  set S' : Set U₁ := {x | x ∈ C ∧ (Θ x).1 = 0} with hS'
  have hS'f : S' = {x | x ∈ C ∧ f' x = 0} := by
    ext x; exact and_congr_right fun hx ↦ by rw [hΘf x (hCs x hx)]
  have hac : σ₁.causality.IsAcausalOn C S' := by
    rw [hS'f]
    exact σ₁.isAcausalOn_level (fun x hx ↦ ((hf' x (hCW x hx)).contMDiffAt (W'.isOpen.mem_nhds (hCW x hx))).mdifferentiableAt hi)
      (fun x hx ↦ (hCN hx).2) 0
  have hcau : σ₁.causality.IsCauchySurfaceOn C S' :=
    (hCC 1 one_ne_zero).isCauchySurfaceOn_of_isLocallyAcausal (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hk
      (fun x hx ↦ hx.1) hCG fun x hx ↦ ⟨C, hx.1, fun y hy z hz h ↦ hac y hy.1 z hz.1 h⟩
  -- read in `V`
  have hE := Causal.isEMorphism_val_restrict σ₁.ambientCausality U₁
  rw [σ₁.ambientCausality_restrict_toSubtype] at hE
  have himg : ((Causal.imageOpens C : Opens V) : Set V) = Subtype.val '' (C : Set U₁) := rfl
  have hSimg : Subtype.val '' S' = D.surface ∩ (Causal.imageOpens C : Opens V) := by
    rw [hS'f]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
      exact ⟨(hf0 x (hCW x hx)).1 h0, x, hx, rfl⟩
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨hx, (hf0 x (hCW x hx)).2 hy⟩, rfl⟩
  refine ⟨Causal.imageOpens C, ⟨x₀, ⟨hx₀Θ, ?_⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change Λ * |(Θ x₀).1| + ‖(Θ x₀).2‖ < ρ
    rw [hΘ₀]; simpa using hρ
  · rintro _ ⟨x, hx, rfl⟩; exact (hCN hx).1.1
  · rintro _ ⟨x, hx, rfl⟩; exact (hCN hx).1.2
  · exact σ₁.globallyHyperbolicOn_imageOpens hCG
  · rw [← hSimg]
    exact (hE.isCauchySurfaceOn_image_iff Subtype.val_injective.injOn le_top himg fun x hx ↦ hx.1).1 hcau
  · -- the cone is the image of a convex set
    have hconv : Convex ℝ {z : ℝ × K | Λ * |z.1| + ‖z.2‖ < ρ} := by
      have h1 : ConvexOn ℝ univ fun z : ℝ × K ↦ Λ * |z.1| + ‖z.2‖ := by
        have a1 : ConvexOn ℝ univ fun z : ℝ × K ↦ ‖z.1‖ := (convexOn_norm convex_univ).comp_linearMap (LinearMap.fst ℝ ℝ K)
        have a2 : ConvexOn ℝ univ fun z : ℝ × K ↦ ‖z.2‖ := (convexOn_norm convex_univ).comp_linearMap (LinearMap.snd ℝ ℝ K)
        exact (a1.smul hΛ.le).add a2
      simpa using h1.convex_lt ρ
    have e : (C : Set U₁) = Θ.symm '' {z : ℝ × K | Λ * |z.1| + ‖z.2‖ < ρ} := by
      ext x
      constructor
      · intro hx; exact ⟨Θ x, hx.2, Θ.left_inv hx.1⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨Θ.map_target (hCT hz), ?_⟩
        rw [mem_preimage, Θ.right_inv (hCT hz)]; exact hz
    rw [himg, e]
    exact (hconv.isPreconnected.image _ (Θ.continuousOn_symm.mono hCT)).image _ continuous_subtype_val.continuousOn

/-- **`Causal.Causality.LocalUniqueness` for the solutions of (4.61), in a region `L`** (ERS Prop 4.63 and Theorem 4.75): `u₁` solves on
`U₁ ⊇ L`, `u₂` on `L`, with the same data on `S ∩ L`. It is the field `localUniq` of `Causal.Causality.RestartsIn`. -/
theorem localUniqueness {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    (hs₁ : IsSolution g F U₁ u₁) (hLU : L ≤ U₁) (hd₁ : D.HasData L u₁) (hs₂ : D.Solves F L u₂) :
    σ₁.ambientCausality.LocalUniqueness (D.surface ∩ L) L (fun O : Opens V ↦ EqOn u₁ u₂ O) := by
  rintro _ ⟨⟨p, rfl⟩, hp⟩
  obtain ⟨O, h1, h2, h3, -, h4, -⟩ := D.exists_localDevelopment hU hg σ₁ hs₁ hLU hd₁ hs₂ hp
  exact ⟨O, h1, h2, h3, _, fun x hx ↦ ⟨hx.1, h2 hx.2⟩, h4⟩

/-- **The case of Prop 4.63**: `L = U₁ ∩ U₂ ⊇ S`. -/
theorem localUniqueness_inf {U₂ : Opens V} {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    (hs₁ : D.Solves F U₁ u₁) (hs₂ : D.Solves F U₂ u₂) (hS₁ : D.surface ⊆ U₁) (hS₂ : D.surface ⊆ U₂) :
    σ₁.ambientCausality.LocalUniqueness D.surface (U₁ ⊓ U₂) (fun O : Opens V ↦ EqOn u₁ u₂ O) := by
  have h := D.localUniqueness hU hg σ₁ hs₁.1 inf_le_left (D.solves_solutionRestricts inf_le_left hs₁).2
    (D.solves_solutionRestricts (inf_le_right : U₁ ⊓ U₂ ≤ U₂) hs₂)
  rwa [inter_eq_left.2 (show D.surface ⊆ ((U₁ ⊓ U₂ : Opens V) : Set V) from subset_inter hS₁ hS₂)] at h

end WaveData

end Quasilinear

end Lorentz
