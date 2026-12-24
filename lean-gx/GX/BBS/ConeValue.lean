import GX.BBS.AnnulusCollar
import GX.BBS.CTCOwn
import GX.BBS.PositiveEvery

/-!
# The Lorentzian distance to the vertex of `e(Σ)`, and the embeddings in `𝒫_α` that keep it (BBS § 7.2)

Research target `T-bbs-s7-cone-value` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N69 § 3); `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. A step towards `bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042–3050); no label is marked (SCOPE (a)). 0 `sorry`, standard axioms only.

`Σ` is a lifted singular HS-surface, `e(Σ)` its suspension at `κ = −1`, `p₀ = x` the vertex; `𝒫_α`, of points `(t, σ, φ)`, is the model of a massive particle of cone angle `α` (`GX.SurgeryKey.particleStructure`), `c` its line.

## The function

`Q = GX.LiftedSingularHSStructure.valQ ω` is `Q` of the developed value, `ω` a choice of directions of the singular rays (`IsRayDir`); it does not depend on `ω` (`valQ_eq_valQ`). `X = GX.kStrX` is the first coordinate of the straightening. The one function of the target is `X(-Q)`. Where `Q ≤ 0` it is `cos d`, `d = coneDist Q = 2 arctan(√(-Q)/2) ∈ [0, π[` (`cos_coneDist`): the distance to `p₀`.
`d` increases strictly along each ray over `ℍ²±(Σ)` (`strictMono_coneDist_ray`), and it is `|t - t₀|` on `c` (`IsConeMap.coneDist_of_rad_eq_zero`).

## Main declarations

* **(1)** `exists_cone_chart`: for `s ∈ ℍ²₊(Σ)` or `ℍ²₋(Σ)`, singular or not, `Σ` compact, there is `α > 0`, the cone angle of every link of `s`, `2π` if `s` is regular, such that for every `t₀` and in every neighbourhood of `s` there are an open `V ∋ s` and an embedding of record `Ψ` of `{p₀} ∪ e(V)` in `𝒫_α`, `p₀ ↦ (t₀, c)`; off `p₀` it is an isomorphism of record from `e(V)` onto an open part of `{t - t₀ > σ}`, respectively `{t₀ - t > σ}`; and `IsConeMap`.
* The common clause, `IsConeMap`: `cos (t - t₀) / cos σ = X(-Q)` on the whole domain, `|t - t₀| < π`, and `Ψ [q, r] = j [Θ q, ρ(q) r]`: `Θ` an isomorphism of record into `𝔢(L)`, `ρ` continuous between two positive constants, `j` an embedding of `e(𝔢(L))` in `𝒫_θ`; and the motion along each ray, in formulas (`IsRayPt`). `IsConeMap.arccos_eq`: `d` is kept. `IsRayPt.sin_eq`: `sin σ / sin (t - t₀)` is constant along a ray; `IsRayPt.lt`: `σ` (off the axis) and `|t - t₀|` (if `a ≠ 0`) increase along it up to `|t - t₀| = π/2`.
* **(2)** `surgery_key_collar_value`: the statement of `GX.AnnulusCollar.surgery_key_collar`, every clause kept, with `IsConeMap` for the same `Ψ`. `exists_keyCollar_value`: the same for one lifted structure.
* **The tools.** `IsConical`, `exists_conical`: rescaled suspensions, singular points allowed; `exists_conical_of_isIso`, `exists_conical_of_isLiftedIso`; `valQ_conical`: they keep `Q`. `valQ_suspPt`, `exists_particle_embedding_value`: `Q` on `e(𝔢(L))`, and `j`.
* **Instance** `instance_cone_value`: every `θ > 0`, the sphere with three singular points of `GX.AnnulusCollar.instance_collar`.

## The proof

At a regular point the inner map is, on the developed vectors, one element of `SO₀(1,2)`, so it keeps `Q`; the regular points are dense and `Q` is continuous off the vertex, at the singular rays too (`GX.LiftedSingularHSStructure.continuousAt_valQ`), so it keeps `Q` everywhere. For `j`, `cos t / cos σ` is the first coordinate of the point of `AdS₃` over the vector.
For (1) at a singular `s` the model is the lifted local model of `Σ`, composed with the flip of `𝔢(L)` if its base point is in `ℍ²₋`, with `ρ = 1`; the vertex is in the source because the map is conical. At a regular `s` it is a chart of `Σ` followed by the inverse of one of `𝔢(L)`, `L` of cone angle `2π`, at a point off the poles, and `ρ` is the ratio of the lifts.

## Hypothesis checklist

| the roadmap | here |
|---|---|
| « `Σ` a lifted regular sphere » | ✓ in (2), the hypotheses of `surgery_key_collar`; weakened in (1): any compact lifted singular HS-surface |
| « every `s ∈ ℍ²₊(Σ)`, singular or not […] dually over `ℍ²₋(Σ)` » | ✓ `b : Bool`; every cone angle |
| « `α` (the cone angle, `2π` at a regular point) » | ✓ |
| « `p₀ ↦ (0, apex)` » | ✓ `(t₀, apex)`, every `t₀` |
| « one function of `valQ`, the same for all `s` » | ✓ `X(-Q)`, in (1) and in (2) |
| « `Ψ [q, r] = j [Θ q, ρ(q) r]` » | ✓ `IsConeMap.form`, `IsConeMap.exists_form` |

## SCOPE (disclosed)

* **(a) The corollary l.3042–3050 is not proved**: no slice and no cylindrical neighbourhood is here.
* **(b) « Lorentzian distance »** is the formula above. That `d` is the supremum of the lengths of the causal curves from `p₀` is not stated.
* **(c) At a regular `s`** the ray of `s` is not sent to the line `c`, which is singular of record in `𝒫_{2π}`, but to a ray off it.
* **(d) `Ψ` in (2) is not every collar**: that each `GX.AnnulusCollar.IsKeyCollar` keeps `d` is not claimed.
* **(e) The sets** `V`, `N` are not explicit.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. The proofs of `exists_conical_of_isIso`, `exists_particle_embedding_value`, `exists_keyCollar_value` and `surgery_key_collar_value` are those of `GX.AnnulusCollar`, with the new clauses.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal
open GX.AnnulusIso GX.DeSitterSide GX.EndsProjective GX.SurgeryKey GX.SurgeryExample GX.SphHemiCone GX.AnnulusCollar
open GX.AnnulusNormalForm (leafSign)

namespace GX.ConeValue

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The distance to the vertex -/

section Dist

/-- **The Lorentzian distance to the vertex**, as a function of `Q` of the developed value: `2 arctan(√(-Q)/2)`. -/
def coneDist (Q : ℝ) : ℝ := 2 * Real.arctan (√(-Q) / 2)

theorem coneDist_nonneg (Q : ℝ) : 0 ≤ coneDist Q := mul_nonneg zero_le_two (Real.arctan_nonneg.2 (by positivity))

theorem coneDist_lt_pi (Q : ℝ) : coneDist Q < Real.pi := by
  have := Real.arctan_lt_pi_div_two (√(-Q) / 2)
  unfold coneDist; linarith

theorem coneDist_pos {Q : ℝ} (hQ : Q < 0) : 0 < coneDist Q := mul_pos two_pos (Real.arctan_pos.2 (div_pos (Real.sqrt_pos.2 (by linarith)) two_pos))

/-- `cos d = X(-Q)`, `X` the profile of the straightening, if `Q ≤ 0`. -/
theorem cos_coneDist {Q : ℝ} (hQ : Q ≤ 0) : Real.cos (coneDist Q) = kStrX (-Q) := by
  have h1 : √(-Q) ^ 2 = -Q := Real.sq_sqrt (by linarith)
  have h2 : (0 : ℝ) < 1 + (√(-Q) / 2) ^ 2 := by positivity
  rw [coneDist, Real.cos_two_mul, Real.cos_arctan, div_pow, Real.sq_sqrt h2.le, one_pow, kStrX_of_nonneg (by linarith : (0 : ℝ) ≤ -Q), div_pow, h1]
  have h3 : (4 : ℝ) + -Q ≠ 0 := by linarith
  rw [show (1 : ℝ) + -Q / 2 ^ 2 = (4 + -Q) / 4 by ring, eq_div_iff h3, sub_mul, one_div_div, mul_assoc, div_mul_cancel₀ _ h3]
  ring

/-- The distance increases as `Q` decreases. -/
theorem coneDist_lt_coneDist {Q Q' : ℝ} (hQ : Q < 0) (h : Q < Q') : coneDist Q' < coneDist Q := by
  have : √(-Q') < √(-Q) := Real.sqrt_lt_sqrt_iff_of_pos (by linarith) |>.2 (by linarith)
  unfold coneDist
  have := Real.arctan_strictMono (show √(-Q') / 2 < √(-Q) / 2 by linarith)
  linarith

end Dist

/-! ## 2. `Q` of the developed value -/

section Value

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {ω : S → 𝕄} {ω' : S' → 𝕄}

/-- `Q` is `0` at the vertex. -/
theorem valQ_vertex (ω : S → 𝕄) {z : Susp S} (hz : z ∈ (Susp.O : Set (Susp S))) : B.valQ ω z = 0 := by
  rw [LiftedSingularHSStructure.valQ, dif_neg]
  rintro ⟨v, h, -⟩
  exact h.ne' hz

/-- `Q [σ, r] = r² Q(V σ)` at a regular `σ`, `V` the lift of any lifted chart at `σ`. -/
theorem valQ_mk_of_mem {a : LiftedChart S} (ha : a ∈ B.atlas) {σ : S} (hσ : σ ∈ a.chart.source) {r : ℝ≥0} (hr : 0 < r) : B.valQ ω (Susp.mk (σ, r)) = Causal.Flat.minkQ ((r : ℝ) • a.lift σ) :=
  B.valQ_eq (LiftedSingularHSStructure.isRad_radial ha (z := Susp.mk (σ, r)) hr (by rw [Susp.dir_mk_of_pos hr]; exact hσ))

/-- **Along a ray `Q` is homogeneous**: `Q [σ, c r] = c² Q [σ, r]`, `σ` singular or not. -/
theorem valQ_mk_mul (σ : S) (c r : ℝ≥0) : B.valQ ω (Susp.mk (σ, c * r)) = (c : ℝ) ^ 2 * B.valQ ω (Susp.mk (σ, r)) := by
  rcases eq_zero_or_pos c with rfl | hc
  · rw [valQ_vertex ω (show Susp.mk (σ, 0 * r) ∈ (Susp.O : Set (Susp S)) from zero_mul r)]; simp
  rcases eq_zero_or_pos r with rfl | hr
  · rw [valQ_vertex ω (show Susp.mk (σ, c * 0) ∈ (Susp.O : Set (Susp S)) from mul_zero c), valQ_vertex ω (show Susp.mk (σ, 0) ∈ (Susp.O : Set (Susp S)) from rfl), mul_zero]
  obtain ⟨w, hw⟩ := LiftedSingularHSStructure.exists_isDir (B := B) (ω := ω) σ
  have key : ∀ r : ℝ≥0, 0 < r → B.valQ ω (Susp.mk (σ, r)) = Causal.Flat.minkQ ((r : ℝ) • w) := fun r hr =>
    B.valQ_eq ⟨hr, w, by rw [Susp.dir_mk_of_pos hr]; exact hw, 1, rfl⟩
  rw [key _ (mul_pos hc hr), key _ hr, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, NNReal.coe_mul]; ring

/-- The regular points of a lifted singular HS-surface are dense. -/
theorem dense_compl_sing (hB : IsLiftedSingularHSSurface S B) : Dense B.singᶜ := by
  refine dense_iff_inter_open.2 fun O hO ⟨s, hs⟩ => ?_
  by_cases hsB : s ∈ B.sing
  · obtain ⟨L, _, C, Δ, φ, hsφ, hφ⟩ := hB.2.2 s hsB
    have ho : IsOpen (φ '' (φ.source ∩ O)) := φ.isOpen_image_source_inter hO
    obtain ⟨_, ⟨y, ⟨hy, hyO⟩, rfl⟩, h⟩ := (BiSusp.dense_compl_poles (S := L)).inter_open_nonempty _ ho ⟨_, s, ⟨hsφ, hs⟩, rfl⟩
    exact ⟨y, hyO, fun h' => h ((hφ.1 y hy).2 h')⟩
  · exact ⟨s, hs, hsB⟩

/-- `Q` is kept by a rescaled suspension, at the points of the singular rays too: `Θ` matches the singular sets, and near every regular point `ρ(q) c(Θ q) = G a(q)` on the lifts, one `G ∈ SO₀(1,2)`. -/
theorem valQ_conical (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') (hω : B.IsRayDir ω) (hω' : B'.IsRayDir ω') {Θ : OpenPartialHomeomorph S S'} (hs : ∀ y ∈ Θ.source, Θ y ∈ B'.sing ↔ y ∈ B.sing) {N : Set S} (hN : IsOpen N) (hNΘ : N ⊆ Θ.source)
    {ρ : N → ℝ≥0} (hρ : Continuous ρ) (h0 : ∀ p, 0 < ρ p)
    (hread : ∀ p : N, ∀ a ∈ B.atlas, (p : S) ∈ a.chart.source → ∀ c ∈ B'.atlas, Θ p ∈ c.chart.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ q : N in 𝓝 p, ((ρ q : ℝ≥0) : ℝ) • c.lift (Θ q) = (G : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift q))
    (p : N) (r : ℝ≥0) : B'.valQ ω' (Susp.mk (Θ p, ρ p * r)) = B.valQ ω (Susp.mk ((p : S), r)) := by
  rcases eq_zero_or_pos r with rfl | hr
  · rw [valQ_vertex ω (show Susp.mk ((p : S), 0) ∈ (Susp.O : Set (Susp S)) from rfl), valQ_vertex ω' (show Susp.mk (Θ p, ρ p * 0) ∈ (Susp.O : Set (Susp S')) from mul_zero _)]
  have hd : Dense ((↑) ⁻¹' B.singᶜ : Set N) := (dense_compl_sing hB).preimage hN.isOpenMap_subtype_val
  have hΘc : Continuous fun p : N => Θ p := continuousOn_iff_continuous_restrict.1 (Θ.continuousOn.mono hNΘ)
  have c1 : Continuous fun p : N => B'.valQ ω' (Susp.mk (Θ p, ρ p * r)) := continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (f := fun p : N => Susp.mk (Θ p, ρ p * r)) (LiftedSingularHSStructure.continuousAt_valQ hB' hω' (show 0 < ρ p * r from mul_pos (h0 p) hr)) (Susp.continuous_mk.comp (hΘc.prodMk (hρ.mul continuous_const))).continuousAt
  have c2 : Continuous fun p : N => B.valQ ω (Susp.mk ((p : S), r)) := continuous_iff_continuousAt.2 fun p =>
    ContinuousAt.comp (f := fun p : N => Susp.mk ((p : S), r)) (LiftedSingularHSStructure.continuousAt_valQ hB hω (show 0 < r from hr)) (Susp.continuous_mk.comp (continuous_subtype_val.prodMk continuous_const)).continuousAt
  refine congrFun (Continuous.ext_on hd c1 c2 fun p hp => ?_) p
  obtain ⟨a, ha, hpa⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing (B := B) hp
  obtain ⟨c, hc, hpc⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing (B := B') (σ := Θ p) fun h => hp ((hs p (hNΘ p.2)).1 h)
  obtain ⟨G, hG⟩ := hread p a ha hpa c hc hpc
  show B'.valQ ω' (Susp.mk (Θ p, ρ p * r)) = B.valQ ω (Susp.mk ((p : S), r))
  rw [valQ_mk_of_mem ha hpa hr, valQ_mk_of_mem hc hpc (mul_pos (h0 p) hr), NNReal.coe_mul, mul_comm, ← smul_smul, hG.self_of_nhds, ← map_smul, Causal.Flat.lorentz.minkQ_apply G.2]

/-- `Q` does not depend on the choice of the directions of the singular rays. -/
theorem valQ_eq_valQ (hB : IsLiftedSingularHSSurface S B) {ω₁ ω₂ : S → 𝕄} (h₁ : B.IsRayDir ω₁) (h₂ : B.IsRayDir ω₂) : B.valQ ω₁ = B.valQ ω₂ := by
  funext z
  obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective z
  have h := valQ_conical hB hB h₂ h₁ (Θ := OpenPartialHomeomorph.refl S) (fun _ _ => Iff.rfl) isOpen_univ (subset_univ _) (ρ := fun _ => 1) continuous_const (fun _ => one_pos) (fun p a ha hpa c hc hpc => by
    obtain ⟨G, hG⟩ := B.compatible a ha c hc p ⟨hpa, hpc⟩
    refine ⟨G, (continuous_subtype_val.continuousAt.eventually hG).mono fun q hq => ?_⟩
    rw [NNReal.coe_one, one_smul]; exact hq) ⟨σ, trivial⟩ r
  rwa [one_mul] at h

/-- Over `ℍ²±(Σ)`, off the vertex, `Q < 0`. -/
theorem valQ_neg (hω : B.IsRayDir ω) {b : Bool} {z : Susp S} (hz : z ∈ suspCone (B.toSingular.hypPart b)) : B.valQ ω z < 0 := by
  obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
  obtain ⟨v, hv⟩ := LiftedSingularHSStructure.exists_isRad (B := B) (ω := ω) h1
  rw [B.valQ_eq hv]
  exact ((hv.hypCone_iff hω b).2 h2).2

/-- **The distance to the vertex increases strictly along every ray over `ℍ²±(Σ)`**, from `0` at the vertex. -/
theorem strictMono_coneDist_ray (hω : B.IsRayDir ω) {b : Bool} {σ : S} (hσ : σ ∈ B.toSingular.hypPart b) : StrictMono fun r : ℝ≥0 => coneDist (B.valQ ω (Susp.mk (σ, r))) := by
  have h1 : B.valQ ω (Susp.mk (σ, 1)) < 0 := valQ_neg hω ⟨(σ, 1), ⟨hσ, mem_Ioi.2 one_pos⟩, rfl⟩
  have key : ∀ r : ℝ≥0, B.valQ ω (Susp.mk (σ, r)) = (r : ℝ) ^ 2 * B.valQ ω (Susp.mk (σ, 1)) := fun r => by rw [← valQ_mk_mul, mul_one]
  intro r r' h
  have h2 : (r : ℝ) < r' := h
  have h3 : (r : ℝ) ^ 2 < (r' : ℝ) ^ 2 := pow_lt_pow_left₀ h2 r.2 two_ne_zero
  show coneDist _ < coneDist _
  rw [key r, key r']
  exact coneDist_lt_coneDist (mul_neg_of_pos_of_neg (by nlinarith [sq_nonneg (r : ℝ)]) h1) (mul_lt_mul_of_neg_right h3 h1)

end Value

/-! ## 3. Conical embeddings -/

section Conical

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {x : Susp S} {x' : Susp S'} {Θ : OpenPartialHomeomorph S S'} {N : Set S}

/-- **A conical embedding** `Φ [q, r] = [Θ q, ρ(q) r]` of `{x} ∪ e(N)` in `e(Σ')`, `κ = −1`, `x`, `x'` the vertices: `Θ` is an isomorphism of record near the open `N`, `ρ` is continuous between two positive constants, `Φ` is an embedding of record onto `{x'} ∪ e(Θ N)`, and it keeps `Q` of the developed value. -/
structure IsConical (B : LiftedSingularHSStructure S) (B' : LiftedSingularHSStructure S') (x : Susp S) (x' : Susp S') (N : Set S) (Θ : OpenPartialHomeomorph S S') (ρ : N → ℝ≥0) (Φ : (insert x (suspCone N) : Set (Susp S)) → Susp S') : Prop where
  isOpen : IsOpen N
  subset : N ⊆ Θ.source
  iso : B.toSingular.IsIso B'.toSingular Θ
  cont : Continuous ρ
  bounds : ∃ m m' : ℝ≥0, 0 < m ∧ ∀ p, m ≤ ρ p ∧ ρ p ≤ m'
  emb : IsEmbeddingOn (B.kSuspStructure (-1)) (insert x (suspCone N)) (B'.kSuspStructure (-1)) Φ
  vertex : Φ ⟨x, mem_insert _ _⟩ = x'
  range_eq : range Φ = insert x' (suspCone (Θ '' N))
  form : ∀ (q : N) (r : ℝ≥0) (z : (insert x (suspCone N) : Set (Susp S))), (z : Susp S) = Susp.mk ((q : S), r) → Φ z = Susp.mk (Θ q, ρ q * r)
  value : ∀ ω, B.IsRayDir ω → ∀ ω', B'.IsRayDir ω' → ∀ z, B'.valQ ω' (Φ z) = B.valQ ω z

/-- Conical embeddings from their data. The set `N` may contain singular points. -/
theorem exists_conical (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') (hΘ : B.toSingular.IsIso B'.toSingular Θ) (hN : IsOpen N) (hNe : N.Nonempty) (hNΘ : N ⊆ Θ.source)
    {ρ : N → ℝ≥0} (hρ : Continuous ρ) {m m' : ℝ≥0} (hm : 0 < m) (hb : ∀ p, m ≤ ρ p ∧ ρ p ≤ m')
    (hread : ∀ p : N, ∀ a ∈ B.atlas, (p : S) ∈ a.chart.source → ∀ c ∈ B'.atlas, Θ p ∈ c.chart.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ q : N in 𝓝 p, ((ρ q : ℝ≥0) : ℝ) • c.lift (Θ q) = (G : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift q))
    (hx : x ∈ (Susp.O : Set (Susp S))) (hx' : x' ∈ (Susp.O : Set (Susp S'))) : ∃ Φ, IsConical B B' x x' N Θ ρ Φ := by
  let φ₁ : N ≃ₜ (Θ '' N : Set S') := Θ.homeomorphOfImageSubsetSource hNΘ rfl
  have hφ₁ : ∀ p : N, (φ₁ p : S') = Θ p := fun _ => rfl
  obtain ⟨Φ, k1, k2⟩ := exists_partial_susp hNe (hNe.image Θ) φ₁ hρ hm (fun p => (hb p).1) (fun p => (hb p).2) hx hx'
  have k3 := partial_susp_reads (-1) (B := B) (B' := B') φ₁ hx hread Φ k2
  have hcase : ∀ z : (insert x (suspCone N) : Set (Susp S)), z = ⟨x, mem_insert _ _⟩ ∨ ∃ (q : N) (r : ℝ≥0), 0 < r ∧ (z : Susp S) = Susp.mk ((q : S), r) := fun z => by
    rcases z.2 with h | ⟨⟨q, r⟩, ⟨h1, h2⟩, h3⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨⟨q, h1⟩, r, h2, h3.symm⟩
  refine ⟨fun z => Φ z, hN, hNΘ, hΘ, hρ, ⟨m, m', hm, hb⟩, ⟨IsEmbedding.subtypeVal.comp Φ.isEmbedding, fun z => ?_, k3⟩, k1, ?_, k2, fun ω hω ω' hω' z => ?_⟩
  · rcases hcase z with rfl | ⟨q, r, hr, hz⟩
    · exact iff_of_true (Or.inl (k1.symm ▸ hx')) (Or.inl hx)
    · rw [k2 q r z hz, hz]
      exact (B'.mk_mem_kSuspSing_iff (q := (Θ q, ρ q * r)) (mul_pos (hm.trans_le (hb q).1) hr)).trans ((hΘ.1 q (hNΘ q.2)).trans (B.mk_mem_kSuspSing_iff (q := ((q : S), r)) hr).symm)
  · rw [show (fun z => (Φ z : Susp S')) = Subtype.val ∘ Φ from rfl, range_comp, Φ.range_coe, image_univ, Subtype.range_coe]
  · rcases hcase z with rfl | ⟨q, r, hr, hz⟩
    · show B'.valQ ω' (Φ _) = _
      rw [k1, valQ_vertex ω hx, valQ_vertex ω' hx']
    · show B'.valQ ω' (Φ z) = _
      rw [k2 q r z hz, hz]
      exact valQ_conical hB hB' hω hω' hΘ.1 hN hNΘ hρ (fun p => hm.trans_le (hb p).1) hread q r

/-- **From an isomorphism of record without singular point**, on a neighbourhood `N` of a closed `K`: `GX.AnnulusCollar.exists_cone_embedding` with `Q` kept. -/
theorem exists_conical_of_isIso [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') (hΘ : B.toSingular.IsIso B'.toSingular Θ) (hs : ∀ y ∈ Θ.source, y ∉ B.sing) {K : Set S} (hK : IsClosed K) (hne : K.Nonempty) (hKΘ : K ⊆ Θ.source)
    (hx : x ∈ (Susp.O : Set (Susp S))) (hx' : x' ∈ (Susp.O : Set (Susp S'))) : ∃ (N : Set S) (ρ : N → ℝ≥0) (Φ : _), K ⊆ N ∧ IsConical B B' x x' N Θ ρ Φ := by
  haveI := hB.1.t2Space
  haveI := hB'.1.t2Space
  obtain ⟨N, hN, hKN, hNΘ⟩ := normal_exists_closure_subset hK Θ.open_source hKΘ
  have hc : IsCompact (closure N) := isClosed_closure.isCompact
  have hcl : Θ '' closure N = closure (Θ '' N) := Subset.antisymm (Θ.continuousOn.mono hNΘ).image_closure (closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn (Θ.continuousOn.mono hNΘ)).isClosed)
  let φ : closure N ≃ₜ closure (Θ '' N) := Θ.homeomorphOfImageSubsetSource hNΘ hcl
  have hφ : ∀ p : closure N, (φ p : S') = Θ p := fun _ => rfl
  have hiso : IsAnnulusIso B.toSingular B'.toSingular N ∅ ∅ (Θ '' N) ∅ ∅ φ := by
    refine ⟨fun p => ?_, fun _ => Iff.rfl, fun _ => Iff.rfl, fun p e he hpe e' he' hpe' => ?_⟩
    · rw [hφ]
      exact ⟨fun ⟨q, hq, hqp⟩ => Θ.injOn (hNΘ (subset_closure hq)) (hNΘ p.2) hqp ▸ hq, fun h => ⟨_, h, rfl⟩⟩
    · obtain ⟨g, hg⟩ := hΘ.2 p (hNΘ p.2) (hs _ (hNΘ p.2)) e he hpe e' he' hpe'
      exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩
  obtain ⟨ρ, m, m', h1, h2, h3, h4⟩ := hiso.exists_radius (B := B) (B' := B') rfl rfl hN hc (eq_empty_of_forall_notMem fun y hy => hs y (hNΘ hy.1) hy.2) (eq_empty_of_forall_notMem fun y hy => by
    rw [← hcl] at hy
    obtain ⟨⟨q, hq, rfl⟩, hy⟩ := hy
    exact hs q (hNΘ hq) ((hΘ.1 q (hNΘ hq)).1 hy))
  let i : N → closure N := inclusion subset_closure
  have hi : Continuous i := continuous_inclusion subset_closure
  obtain ⟨Φ, hΦ⟩ := exists_conical (x := x) (x' := x') hB hB' hΘ hN (hne.mono hKN) (subset_closure.trans hNΘ) (ρ := ρ ∘ i) (h1.comp hi) h2 (fun p => h3 _) (fun p a ha hpa c hc hpc => by
    obtain ⟨g, hg⟩ := h4 (i p) a ha hpa c hc hpc
    exact ⟨g, hi.continuousAt.eventually hg⟩) hx hx'
  exact ⟨N, ρ ∘ i, Φ, hKN, hΦ⟩

/-- **From a lifted isomorphism**, singular points allowed: the radius is kept, `ρ = 1`. -/
theorem exists_conical_of_isLiftedIso (hB : IsLiftedSingularHSSurface S B) (hB' : IsLiftedSingularHSSurface S' B') (hΘ : B.IsLiftedIso B' Θ) (hN : IsOpen N) (hNe : N.Nonempty) (hNΘ : N ⊆ Θ.source)
    (hx : x ∈ (Susp.O : Set (Susp S))) (hx' : x' ∈ (Susp.O : Set (Susp S'))) : ∃ Φ, IsConical B B' x x' N Θ (fun _ => 1) Φ :=
  exists_conical hB hB' hΘ.isIso hN hNe hNΘ continuous_const one_pos (fun _ => ⟨le_rfl, le_rfl⟩) (fun p a ha hpa c hc hpc => by
    obtain ⟨G, hG⟩ := hΘ.2 p (hNΘ p.2) (LiftedSingularHSStructure.notMem_sing_of_mem_chart ha hpa) a ha hpa c hc hpc
    refine ⟨G, (continuous_subtype_val.continuousAt.eventually hG).mono fun q hq => ?_⟩
    rw [NNReal.coe_one, one_smul]; exact hq) hx hx'

/-- Lifted isomorphisms compose. -/
theorem isLiftedIso_trans {S'' : Type*} [TopologicalSpace S''] {B'' : LiftedSingularHSStructure S''} {φ : OpenPartialHomeomorph S S'} {ψ : OpenPartialHomeomorph S' S''} (h : B.IsLiftedIso B' φ) (h' : B'.IsLiftedIso B'' ψ) : B.IsLiftedIso B'' (φ.trans ψ) := by
  have hm : ∀ y ∈ (φ.trans ψ).source, y ∈ φ.source ∧ φ y ∈ ψ.source := fun y hy => by rwa [OpenPartialHomeomorph.trans_source] at hy
  refine ⟨fun y hy => (h'.1 _ (hm y hy).2).trans (h.1 _ (hm y hy).1), fun y hy hys a ha hya c hc hyc => ?_⟩
  have h1 : φ y ∉ B'.sing := fun h1 => hys ((h.1 _ (hm y hy).1).1 h1)
  obtain ⟨b, hb, hyb⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing h1
  obtain ⟨g, hg⟩ := h.2 y (hm y hy).1 hys a ha hya b hb hyb
  obtain ⟨g', hg'⟩ := h'.2 _ (hm y hy).2 h1 b hb hyb c hc hyc
  refine ⟨g' * g, ?_⟩
  filter_upwards [hg, (φ.continuousAt (hm y hy).1).eventually hg'] with q h2 h3
  show c.lift (ψ (φ q)) = (g' : 𝕄 ≃ₗ[ℝ] 𝕄) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift q))
  rw [h3, h2]

end Conical

/-! ## 4. `e(𝔢(L))` in `𝒫_θ`, with the value -/

section Particle

open AdSCover

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `Q` on `e(𝔢(L))` is `Q` of the developed vector, at the poles too. -/
theorem valQ_suspPt (Δ : C.DevData) {ω : BiSusp L → 𝕄} (hω : Δ.liftedSusp.IsRayDir ω) (q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) : Δ.liftedSusp.valQ ω (Δ.suspPt q) = Causal.Flat.minkQ (Δ.suspDev q) := by
  haveI := C.nonempty
  obtain ⟨⟨s, τ⟩, r⟩ := q
  rcases eq_zero_or_pos r with rfl | hr
  · rw [valQ_vertex ω (show Δ.suspPt ((s, τ), 0) ∈ (Susp.O : Set (Susp (BiSusp L))) from rfl)]
    simp [GammaLinkCircle.DevData.suspDev, Causal.Flat.minkQ]
  have hi : Continuous fun τ : Icc (0 : ℝ) Real.pi => (((s, τ), r) : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) := by fun_prop
  have c1 : Continuous fun τ : Icc (0 : ℝ) Real.pi => Δ.liftedSusp.valQ ω (Δ.suspPt ((s, τ), r)) := continuous_iff_continuousAt.2 fun τ =>
    ContinuousAt.comp (f := fun τ : Icc (0 : ℝ) Real.pi => Δ.suspPt ((s, τ), r)) (LiftedSingularHSStructure.continuousAt_valQ Δ.isLiftedSingularHSSurface hω (show 0 < r from hr)) (Δ.continuous_suspPt.comp hi).continuousAt
  have c2 : Continuous fun τ : Icc (0 : ℝ) Real.pi => Causal.Flat.minkQ (Δ.suspDev ((s, τ), r)) := Causal.Flat.continuous_minkQ.comp (Δ.continuous_suspDev.comp hi)
  have hd : Dense {τ : Icc (0 : ℝ) Real.pi | 0 < (τ : ℝ) ∧ (τ : ℝ) < Real.pi} := by
    intro τ
    have hcl : (τ : ℝ) ∈ closure (Ioo 0 Real.pi) := by rw [closure_Ioo Real.pi_pos.ne]; exact τ.2
    haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
    rw [show τ = projIcc 0 Real.pi Real.pi_pos.le τ from (projIcc_val _ _).symm]
    refine mem_closure_of_tendsto (b := 𝓝[Ioo 0 Real.pi] (τ : ℝ)) ((continuous_projIcc.tendsto _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun u hu => ?_)
    simp only [mem_setOf_eq, projIcc_of_mem _ (Ioo_subset_Icc_self hu)]
    exact hu
  refine congrFun (Continuous.ext_on hd c1 c2 fun τ hτ => ?_) τ
  have hreg : BiSusp.mk (Δ.E s) τ ∉ Δ.liftedSusp.sing := BiSusp.notMem_poles_iff.2 (by rw [BiSusp.ht_mk]; exact hτ)
  obtain ⟨a, ha, hya⟩ := LiftedSingularHSStructure.exists_atlas_of_notMem_sing hreg
  have hz : Susp.mk (BiSusp.mk (Δ.E s) τ, r) ∈ (a.kConeChart (-1)).source := LiftedSingularHSStructure.mem_kConeChart_source_iff.2 ⟨hr, by rw [Susp.dir_mk_of_pos hr]; exact hya⟩
  obtain ⟨g, hg⟩ := GammaLinkCircle.DevData.eventually_kChart_lift (Δ := Δ) (κ := -1) (X := Unit) (x₀ := ()) ⟨a, ha, rfl⟩ (ŝ := fun _ => s) continuous_const (τ := fun _ => τ) (ρ := fun _ => r) hz
  have h1 := hg.self_of_nhds
  rw [LiftedChart.coe_kConeChart, ← kStraight_lorentz (-1) (g : Causal.Flat.lorentz 2).2] at h1
  have h2 := kStraight_injective (-1) h1
  show Δ.liftedSusp.valQ ω (Susp.mk (BiSusp.mk (Δ.E s) τ, r)) = _
  rw [valQ_mk_of_mem ha hya hr]
  refine (congrArg Causal.Flat.minkQ h2).trans ?_
  rw [Causal.Flat.lorentz.minkQ_apply (g : Causal.Flat.lorentz 2).2]; rfl

/-- `cos t / cos σ = X(-Q u)` at the point of `ũAdS₃` over a vector `u`, `σ` its distance to the line `c`. -/
theorem cos_div_cos_adsConeLift (u : 𝕄) : Real.cos (adsConeLift 1 u).angle / Real.cos (Real.arctan ‖(adsConeLift 1 u).space‖) = kStrX (-Causal.Flat.minkQ u) := by
  have hcov := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) u
  rw [one_smul] at hcov
  have h1 : adsRad (adsConeLift 1 u).space * Real.cos (adsConeLift 1 u).angle = kStrX (-1 * Causal.Flat.minkQ u) := congrArg Prod.fst hcov
  rw [Real.cos_arctan, div_div_eq_mul_div, div_one, mul_comm, ← neg_one_mul]
  exact h1

/-- The point of `ũAdS₃` over `r v`: its time and its distance to the line `c`. -/
theorem adsConeLift_ray (r : ℝ≥0) (v : 𝕄) :
    Real.cos (adsConeLift 1 ((r : ℝ) • v)).angle = Real.cos (Real.arctan ‖(adsConeLift 1 ((r : ℝ) • v)).space‖) * kStrX ((v.1 ^ 2 - ‖v.2‖ ^ 2) * (r : ℝ) ^ 2) ∧
      Real.sin (adsConeLift 1 ((r : ℝ) • v)).angle = Real.cos (Real.arctan ‖(adsConeLift 1 ((r : ℝ) • v)).space‖) * (kStrM ((v.1 ^ 2 - ‖v.2‖ ^ 2) * (r : ℝ) ^ 2) * r * v.1) ∧
      Real.tan (Real.arctan ‖(adsConeLift 1 ((r : ℝ) • v)).space‖) = kStrM ((v.1 ^ 2 - ‖v.2‖ ^ 2) * (r : ℝ) ^ 2) * r * ‖v.2‖ := by
  have hQ : -1 * Causal.Flat.minkQ ((r : ℝ) • v) = (v.1 ^ 2 - ‖v.2‖ ^ 2) * (r : ℝ) ^ 2 := by
    rw [Causal.Flat.minkQ_smul, Causal.Flat.minkQ]; ring
  have hcov := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) ((r : ℝ) • v)
  rw [one_smul] at hcov
  have h1 : adsRad (adsConeLift 1 ((r : ℝ) • v)).space * Real.cos (adsConeLift 1 ((r : ℝ) • v)).angle = kStrX (-1 * Causal.Flat.minkQ ((r : ℝ) • v)) := congrArg Prod.fst hcov
  have h2 : adsRad (adsConeLift 1 ((r : ℝ) • v)).space * Real.sin (adsConeLift 1 ((r : ℝ) • v)).angle = kStrM (-1 * Causal.Flat.minkQ ((r : ℝ) • v)) * ((r : ℝ) * v.1) := congrArg (fun q : KAmb 2 => q.2.1) hcov
  have h3 : ‖(adsConeLift 1 ((r : ℝ) • v)).space‖ = kStrM (-1 * Causal.Flat.minkQ ((r : ℝ) • v)) * ((r : ℝ) * ‖v.2‖) := by
    rw [adsConeLift_space, norm_smul, Real.norm_of_nonneg (kStrM_pos _).le]
    show _ * ‖(r : ℝ) • v.2‖ = _
    rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg r)]
  have h4 : Real.cos (Real.arctan ‖(adsConeLift 1 ((r : ℝ) • v)).space‖) * adsRad (adsConeLift 1 ((r : ℝ) • v)).space = 1 := by
    rw [Real.cos_arctan]; exact one_div_mul_cancel (adsRad_pos _).ne'
  rw [hQ] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1, ← mul_assoc, h4, one_mul]
  · rw [mul_assoc (kStrM _), ← h2, ← mul_assoc, h4, one_mul]
  · rw [Real.tan_arctan, h3, mul_assoc]

/-- **The motion along a ray** of `𝒫_θ` from `(t₀, c)`: `w = (t, σ, φ)` is the point of parameter `r` of the ray of time part `a`, space part `b`, angle `φ`. With `y = (a² - b²) r²`, `X = GX.kStrX`, `m = GX.kStrM`: `cos (t - t₀) = X(y) cos σ`, `sin (t - t₀) = m(y) r a cos σ`, `tan σ = m(y) r b`. -/
def IsRayPt {θ : ℝ} (t₀ a b : ℝ) (φ : AddCircle θ) (r : ℝ) (w : ParticleSpace θ) : Prop :=
  Real.cos (w.1 - t₀) = Real.cos (rad w.2) * kStrX ((a ^ 2 - b ^ 2) * r ^ 2) ∧ Real.sin (w.1 - t₀) = Real.cos (rad w.2) * (kStrM ((a ^ 2 - b ^ 2) * r ^ 2) * r * a) ∧
    Real.tan (rad w.2) = kStrM ((a ^ 2 - b ^ 2) * r ^ 2) * r * b ∧ ∃ h h', w.2 = SphHemiCone.mk ⟨rad w.2, φ, h, h'⟩

/-- `GX.AnnulusCollar.exists_particle_embedding_sided` with the value: `cos (t - t₀) / cos σ = X(-Q)` along the embedding `j` of `e(𝔢(L))` in `𝒫_θ`; and with the motion along each ray (`IsRayPt`). -/
theorem exists_particle_embedding_value {θ : ℝ} [Fact (0 < θ)] (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = θ) (t₀ : ℝ) :
    ∃ j : Susp (BiSusp L) → ParticleSpace θ, (Δ.liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j ∧ (∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), j x = (t₀, apex)) ∧
      range j = {w | |w.1 - t₀| < Real.pi ∧ -1 < Real.cos (w.1 - t₀) / Real.cos (rad w.2)} ∧
      (∀ b z, z ∈ suspCone (Δ.liftedSusp.toSingular.hypPart b) ↔ rad (j z).2 < leafSign b * ((j z).1 - t₀)) ∧
      (∀ ω, Δ.liftedSusp.IsRayDir ω → ∀ z, Real.cos ((j z).1 - t₀) / Real.cos (rad (j z).2) = kStrX (-(Δ.liftedSusp.valQ ω z))) ∧
      ∀ y : BiSusp L, ∃ (a b : ℝ) (φ : AddCircle θ), 0 ≤ b ∧ ∀ r : ℝ≥0, IsRayPt t₀ a b φ r (j (Susp.mk (y, r))) := by
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece (b := true) hp)
  obtain ⟨Φ, c, hc, hΦ, hΦ1, hΦi, -, hcone⟩ := Δ.exists_angle F
  have hcθ : θ = |c| := hC.symm.trans hcone
  obtain ⟨j, h1, h2, h3⟩ := exists_openEmbedding Δ F hΦ hΦ1 hΦi hcθ Fact.out hc
  have hv : ∀ q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0, q.2 = 0 → j (Δ.suspPt q) = (0, apex) := fun q hq => by
    have h4 : frameVec Δ F q = 0 := by
      have : Δ.suspDev q = 0 := by simp [GammaLinkCircle.DevData.suspDev, hq]
      rw [frameVec, this]; exact map_zero _
    have h5 : (0 : ℝ) ≤ Causal.Flat.minkQ (0 : 𝕄) := by simp [Causal.Flat.minkQ]
    have h6 : rayDist Δ F q = 0 := (rayDist_eq_zero_iff Δ F q).2 (by rw [hq]; simp)
    rw [← abs_angle_le_iff, ← h4] at h5
    change _ ≤ rayDist Δ F q at h5
    rw [h6] at h5
    rw [h3]
    exact Prod.ext (abs_nonpos_iff.1 h5) (mk_eq_apex h6)
  refine ⟨SurgeryKey.timeShift θ t₀ ∘ j, (isIsometricEmbedding_timeShift t₀).comp (isIsometricEmbedding_of_coord Δ F hΦ hc h1 h3), fun x hx => ?_, ?_, fun b z => ?_, fun ω hω z => ?_, fun y => ?_⟩
  · obtain ⟨q, rfl⟩ := surjective_suspPt Δ x
    rw [Function.comp_apply, hv q hx, SurgeryKey.timeShift_apply, zero_add]
  · rw [range_comp, h2]
    ext w
    constructor
    · rintro ⟨z, ⟨h5, h6⟩, rfl⟩
      rw [SurgeryKey.timeShift_apply]; simp only [mem_setOf_eq, add_sub_cancel_right]; exact ⟨h5, h6⟩
    · rintro ⟨h5, h6⟩
      exact ⟨(w.1 - t₀, w.2), ⟨h5, h6⟩, by rw [SurgeryKey.timeShift_apply]; exact Prod.ext (sub_add_cancel _ _) rfl⟩
  · rw [Function.comp_apply, SurgeryKey.timeShift_apply, add_sub_cancel_right, Δ.toSingular_liftedSusp, LiftedSingularHSStructure.mem_suspCone_iff]
    show _ ↔ rad (j z).2 < leafSign b * (j z).1
    obtain ⟨q, rfl⟩ := surjective_suspPt Δ z
    rcases eq_zero_or_pos q.2 with h | h
    · rw [hv q h]
      refine iff_of_false (fun h4 => h4.1.ne' h) ?_
      show ¬ rad (apex : SphHemiCone θ) < leafSign b * 0
      rw [rad_eq_zero.2 rfl, mul_zero]; exact lt_irrefl _
    · have h4 : (Δ.suspPt q).dir = BiSusp.mk (Δ.E q.1.1) q.1.2 := Susp.dir_mk_of_pos h
      have h5 : 0 < (Δ.suspPt q).r := h
      have hne := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne q.1.1) q.1.2
      have hne' : ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (Δ.vlift q.1.1) q.1.2) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hne
      have h6 : frameVec Δ F q = (q.2 : ℝ) • ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (Δ.vlift q.1.1) q.1.2) := map_smul ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) _ _
      have hr : (0 : ℝ) < q.2 := NNReal.coe_pos.2 h
      have h7 : frameVec Δ F q ≠ 0 := h6 ▸ smul_ne_zero hr.ne' hne'
      rw [h4, and_iff_right h5, mem_hypPart_iff_arcPt Δ hp, h3, ← HS.smul_mem_piece_iff (F.A⁻¹)]
      show F.A⁻¹ • rayNormalize C.pt _ ∈ _ ↔ rad (SphHemiCone.mk _) < leafSign b * (adsConeLift 1 (frameVec Δ F q)).angle
      rw [rad_mk, lorentz_smul_rayNormalize _ hne, ← rayNormalize_smul_of_pos C.pt hne' hr, ← h6, GX.AnnulusCollar.rayNormalize_mem_hypPiece_iff b C.pt h7, ← not_le (a := (0 : ℝ)), ← abs_angle_le_iff]
      show (¬ |(adsConeLift 1 (frameVec Δ F q)).angle| ≤ rayDist Δ F q) ∧ _ ↔ rayDist Δ F q < _
      have h8 := rayDist_nonneg Δ F q
      obtain ⟨h9, h10⟩ := angle_sign (frameVec Δ F q)
      rw [not_le, lt_abs]
      cases b
      · show _ ∧ 0 < (-1 : ℝ) * _ ↔ _ < (-1 : ℝ) * _
        rw [neg_one_mul, neg_one_mul, neg_pos, ← h10]
        constructor
        · rintro ⟨h11 | h11, h12⟩ <;> linarith
        · intro h11; exact ⟨Or.inr h11, by linarith⟩
      · show _ ∧ 0 < (1 : ℝ) * _ ↔ _ < (1 : ℝ) * _
        rw [one_mul, one_mul, ← h9]
        constructor
        · rintro ⟨h11 | h11, h12⟩ <;> linarith
        · intro h11; exact ⟨Or.inl h11, by linarith⟩
  · rw [Function.comp_apply, SurgeryKey.timeShift_apply, add_sub_cancel_right]
    show Real.cos (j z).1 / Real.cos (rad (j z).2) = _
    obtain ⟨q, rfl⟩ := surjective_suspPt Δ z
    have h4 : Causal.Flat.minkQ (frameVec Δ F q) = Causal.Flat.minkQ (Δ.suspDev q) := Causal.Flat.lorentz.minkQ_apply (F.A⁻¹).2 _
    rw [valQ_suspPt Δ hω, h3, ← h4, ← cos_div_cos_adsConeLift]
    show Real.cos (adsConeLift 1 (frameVec Δ F q)).angle / Real.cos (rad (SphHemiCone.mk _)) = _
    rw [rad_mk]; rfl
  · obtain ⟨⟨⟨s, τ⟩, r₁⟩, hq⟩ := surjective_suspPt Δ (Susp.mk (y, 1))
    have hr₁ : r₁ = 1 := congrArg Susp.r hq
    subst hr₁
    have hy : BiSusp.mk (Δ.E s) τ = y := by
      have h4 := congrArg Susp.dir hq
      rwa [show Δ.suspPt ((s, τ), 1) = Susp.mk (BiSusp.mk (Δ.E s) τ, 1) from rfl, Susp.dir_mk_of_pos one_pos, Susp.dir_mk_of_pos one_pos] at h4
    subst hy
    refine ⟨(frameVec Δ F ((s, τ), 1)).1, ‖(frameVec Δ F ((s, τ), 1)).2‖, (Φ s : AddCircle θ), norm_nonneg _, fun r => ?_⟩
    have h4 : frameVec Δ F ((s, τ), r) = (r : ℝ) • frameVec Δ F ((s, τ), 1) := by
      have h5 : Δ.suspDev ((s, τ), r) = (r : ℝ) • Δ.suspDev ((s, τ), 1) := by simp [GammaLinkCircle.DevData.suspDev]
      rw [frameVec, h5]; exact map_smul ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) _ _
    have h6 : (j (Susp.mk (BiSusp.mk (Δ.E s) τ, r))) = toParticle Δ F Φ θ ((s, τ), r) := h3 ((s, τ), r)
    rw [Function.comp_apply, SurgeryKey.timeShift_apply, h6, IsRayPt]
    have h7 := adsConeLift_ray r (frameVec Δ F ((s, τ), 1))
    rw [← h4] at h7
    show Real.cos ((adsConeLift 1 (frameVec Δ F ((s, τ), r))).angle + t₀ - t₀) = Real.cos (rad (SphHemiCone.mk _)) * _ ∧ Real.sin ((adsConeLift 1 (frameVec Δ F ((s, τ), r))).angle + t₀ - t₀) = Real.cos (rad (SphHemiCone.mk _)) * _ ∧ Real.tan (rad (SphHemiCone.mk _)) = _ ∧ _
    rw [add_sub_cancel_right, rad_mk]
    refine ⟨h7.1, h7.2.1, h7.2.2, rad_nonneg _, rad_lt _, ?_⟩
    show SphHemiCone.mk _ = SphHemiCone.mk _
    congr 2
    show rayDist Δ F _ = rad (SphHemiCone.mk _)
    rw [rad_mk]

end Particle

/-! ## 5. Conical embeddings in `𝒫_θ` -/

section ConeMap

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'} {x : Susp S} {x' : Susp S'} {Θ : OpenPartialHomeomorph S S'} {N : Set S} {ρ : N → ℝ≥0} {Φ : (insert x (suspCone N) : Set (Susp S)) → Susp S'}

/-- Off the vertex the image is `e(Θ N)`. -/
theorem IsConical.image_ne (h : IsConical B B' x x' N Θ ρ Φ) (hx' : x' ∈ (Susp.O : Set (Susp S'))) : Φ '' {z | (z : Susp S) ≠ x} = suspCone (Θ '' N) := by
  have hinj := h.emb.embedding.injective
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h.range_eq ▸ mem_range_self z : Φ z ∈ insert x' (suspCone (Θ '' N))).resolve_left fun h1 => hz (congrArg Subtype.val (hinj (h1.trans h.vertex.symm)))
  · intro hy
    obtain ⟨z, rfl⟩ : y ∈ range Φ := h.range_eq ▸ Or.inr hy
    refine ⟨z, fun hz => notMem_suspCone_of_mem_O hx' (Θ '' N) ?_, rfl⟩
    obtain rfl : z = ⟨x, mem_insert _ _⟩ := Subtype.ext hz
    rwa [h.vertex] at hy

/-- The image off the vertex is open. -/
theorem IsConical.isOpen_image (h : IsConical B B' x x' N Θ ρ Φ) (hx' : x' ∈ (Susp.O : Set (Susp S'))) : IsOpen (Φ '' {z | (z : Susp S) ≠ x}) := by
  rw [h.image_ne hx']
  exact SurgeryKey.isOpen_suspCone (Θ.isOpen_image_of_subset_source h.isOpen h.subset)

variable {θ : ℝ} [Fact (0 < θ)] {t₀ : ℝ} {Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ}

/-- `Ψ` is conical and keeps the distance to the vertex. `form`: `Ψ [q, r] = j [Θ q, ρ(q) r]`, `Θ` an isomorphism of record from the open `N` into `𝔢(L)`, `L` a circle of cone angle `θ` over a point of `ℍ²₊`, `ρ` continuous between two positive constants, and `j` an embedding of `e(𝔢(L))` in `𝒫_θ`, the vertex to `(t₀, c)`, its future to `{t - t₀ > σ}`, its past to `{t₀ - t > σ}`;
`value`: `cos (t - t₀) / cos σ = X(-Q)`, `X = GX.kStrX` and `Q = GX.LiftedSingularHSStructure.valQ` of the developed value; `strip`: `|t - t₀| < π`; `ray`: the motion along each ray (`IsRayPt`), a clause of its own, since `form` lists for `j` only that it is an embedding of record, its value at the vertex and the images of the two cones. -/
structure IsConeMap (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ) : Prop where
  form : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (x' : Susp (BiSusp L)) (Θ : OpenPartialHomeomorph S (BiSusp L)) (ρ : N → ℝ≥0) (Φ : (insert x (suspCone N) : Set (Susp S)) → Susp (BiSusp L)) (j : Susp (BiSusp L) → ParticleSpace θ),
    C.pt ∈ HS.piece 2 .hypPlus ∧ C.coneAngle = θ ∧ x' ∈ (Susp.O : Set (Susp (BiSusp L))) ∧ IsConical B Δ.liftedSusp x x' N Θ ρ Φ ∧ (Δ.liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j ∧ (∀ y ∈ (Susp.O : Set (Susp (BiSusp L))), j y = (t₀, apex)) ∧
      (∀ b y, y ∈ suspCone (Δ.liftedSusp.toSingular.hypPart b) ↔ rad (j y).2 < leafSign b * ((j y).1 - t₀)) ∧ ∀ z, Ψ z = j (Φ z)
  strip : ∀ z, |(Ψ z).1 - t₀| < Real.pi
  value : ∀ ω, B.IsRayDir ω → ∀ z, Real.cos ((Ψ z).1 - t₀) / Real.cos (rad (Ψ z).2) = kStrX (-(B.valQ ω z))
  ray : ∀ q ∈ N, ∃ (a b : ℝ) (φ : AddCircle θ), 0 ≤ b ∧ ∀ (r : ℝ≥0) (z : (insert x (suspCone N) : Set (Susp S))), (z : Susp S) = Susp.mk (q, r) → IsRayPt t₀ a b φ r (Ψ z)

omit [Fact (0 < θ)] in
/-- **The direction is constant along a ray**: `b sin (t - t₀) = a sin σ`; so `sin σ / sin (t - t₀)`, for `a ≠ 0`, does not depend on `r`; for `a > b`, a ray to the future, it is the `tanh` of the distance in `ℍ²` of the direction to the axis, and for `a < -b` minus that. -/
theorem IsRayPt.sin_eq {a b r : ℝ} {φ : AddCircle θ} {w : ParticleSpace θ} (h : IsRayPt t₀ a b φ r w) : b * Real.sin (w.1 - t₀) = a * Real.sin (rad w.2) := by
  have hc : 0 < Real.cos (rad w.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg w.2, Real.pi_pos], rad_lt w.2⟩
  have h1 := h.2.2.1
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at h1
  rw [h1, h.2.1]; ring

/-- The parameter `m(y r²) r` increases with `r` as long as `X(y r²) ≥ 0`, and `X` stays `≥ 0` before. -/
theorem kStrM_mul_lt {y r r' : ℝ} (hr : 0 ≤ r) (h : r < r') (hX : 0 ≤ kStrX (y * r' ^ 2)) : kStrM (y * r ^ 2) * r < kStrM (y * r' ^ 2) * r' ∧ 0 ≤ kStrX (y * r ^ 2) := by
  have h2 : r ^ 2 < r' ^ 2 := pow_lt_pow_left₀ h hr two_ne_zero
  rcases le_or_gt y 0 with hy | hy
  · have k : ∀ u : ℝ, y * u ^ 2 ≤ 0 := fun u => mul_nonpos_of_nonpos_of_nonneg hy (sq_nonneg u)
    rw [kStrM_of_nonpos (k r), kStrM_of_nonpos (k r'), kStrX_of_nonpos (k r)]
    exact ⟨by linarith, Real.sqrt_nonneg _⟩
  · have k : ∀ u : ℝ, 0 ≤ y * u ^ 2 := fun u => mul_nonneg hy.le (sq_nonneg u)
    have k2 : y * r ^ 2 < y * r' ^ 2 := mul_lt_mul_of_pos_left h2 hy
    rw [kStrX_of_nonneg (k r'), div_nonneg_iff] at hX
    have k3 : y * r' ^ 2 ≤ 4 := by rcases hX with h | h <;> linarith [h.1, h.2, k r']
    rw [kStrM_of_nonneg (k r), kStrM_of_nonneg (k r'), kStrX_of_nonneg (k r)]
    refine ⟨?_, div_nonneg (by linarith) (by linarith [k r])⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith [k r]) (by linarith [k r'])]
    have k4 : y * (r * r') < 4 := by nlinarith [mul_pos hy (show 0 < r' by linarith)]
    nlinarith [mul_pos (show 0 < r' - r by linarith) (show 0 < 4 - y * (r * r') by linarith)]

omit [Fact (0 < θ)] in
/-- **Up to `|t - t₀| = π/2` the distance `σ` and the time increase along a ray** `r ↦ w r`: if `r < r'` and `|t' - t₀| ≤ π/2`, then `σ < σ'` off the axis (`b > 0`), and `t < t'` on a ray with `a > 0`, `t' < t` on one with `a < 0`. Beyond, `σ` decreases on the time-like rays off the axis (not stated here). -/
theorem IsRayPt.lt {a b r r' : ℝ} {φ : AddCircle θ} {w w' : ParticleSpace θ} (h : IsRayPt t₀ a b φ r w) (h' : IsRayPt t₀ a b φ r' w') (hr : 0 ≤ r) (hrr : r < r') (hw : |w.1 - t₀| < Real.pi) (hw' : |w'.1 - t₀| ≤ Real.pi / 2) :
    (0 < b → rad w.2 < rad w'.2) ∧ (0 < a → w.1 < w'.1) ∧ (a < 0 → w'.1 < w.1) := by
  have hc : ∀ w : ParticleSpace θ, 0 < Real.cos (rad w.2) := fun w => Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg w.2, Real.pi_pos], rad_lt w.2⟩
  have hX : 0 ≤ kStrX ((a ^ 2 - b ^ 2) * r' ^ 2) := by
    have := Real.cos_nonneg_of_mem_Icc (abs_le.1 hw')
    rw [h'.1] at this; exact (mul_nonneg_iff_of_pos_left (hc w')).1 this
  obtain ⟨h1, h2⟩ := kStrM_mul_lt hr hrr hX
  have h0 : 0 ≤ kStrM ((a ^ 2 - b ^ 2) * r ^ 2) * r := mul_nonneg (kStrM_pos _).le hr
  have hwc : |w.1 - t₀| ≤ Real.pi / 2 := by
    by_contra h3
    have h4 := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h3) (by linarith [Real.pi_pos])
    rw [Real.cos_abs, h.1] at h4
    exact absurd h4 (not_lt.2 (mul_nonneg (hc w).le h2))
  obtain ⟨-, a2, a3, -⟩ := h
  obtain ⟨-, b2, b3, -⟩ := h'
  generalize kStrM ((a ^ 2 - b ^ 2) * r ^ 2) * r = s at *
  generalize kStrM ((a ^ 2 - b ^ 2) * r' ^ 2) * r' = s' at *
  -- `sin (t - t₀) = a s / √(1 + b² s²)`, increasing in `s`
  have key : ∀ (w : ParticleSpace θ) (s : ℝ), Real.tan (rad w.2) = s * b → Real.cos (rad w.2) = 1 / √(1 + (s * b) ^ 2) := fun w s h3 => by
    rw [← h3, ← Real.cos_arctan, Real.arctan_tan (by linarith [rad_nonneg w.2, Real.pi_pos]) (rad_lt w.2)]
  have hmono : 1 / √(1 + (s * b) ^ 2) * s < 1 / √(1 + (s' * b) ^ 2) * s' := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (h0.trans h1.le) (Real.sqrt_nonneg _)) ?_
    rw [mul_pow s √(1 + (s' * b) ^ 2), mul_pow s' √(1 + (s * b) ^ 2), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [pow_lt_pow_left₀ h1 h0 two_ne_zero]
  rw [key w s a3] at a2
  rw [key w' s' b3] at b2
  have hsin := Real.strictMonoOn_sin.lt_iff_lt (abs_le.1 hwc) (abs_le.1 hw')
  have hsin' := Real.strictMonoOn_sin.lt_iff_lt (abs_le.1 hw') (abs_le.1 hwc)
  refine ⟨fun hb => ?_, fun ha => ?_, fun ha => ?_⟩
  · by_contra h3
    have h4 := Real.strictMonoOn_tan.monotoneOn ⟨by linarith [rad_nonneg w'.2, Real.pi_pos], rad_lt w'.2⟩ ⟨by linarith [rad_nonneg w.2, Real.pi_pos], rad_lt w.2⟩ (not_lt.1 h3)
    rw [a3, b3] at h4
    nlinarith
  · have := hsin.1 (by rw [a2, b2]; nlinarith)
    linarith
  · have := hsin'.1 (by rw [a2, b2]; nlinarith)
    linarith

/-- `Ψ` keeps the distance `d` to the vertex where `Q ≤ 0`: the `d ∈ [0, π[` with `cos d = cos (t - t₀) / cos σ` is `coneDist Q`. -/
theorem IsConeMap.arccos_eq (h : IsConeMap B x t₀ N Ψ) {ω : S → 𝕄} (hω : B.IsRayDir ω) (z : (insert x (suspCone N) : Set (Susp S))) (hz : B.valQ ω z ≤ 0) :
    Real.arccos (Real.cos ((Ψ z).1 - t₀) / Real.cos (rad (Ψ z).2)) = coneDist (B.valQ ω z) := by
  rw [h.value ω hω, ← cos_coneDist hz, Real.arccos_cos (coneDist_nonneg _) (coneDist_lt_pi _).le]

/-- **On the line of `𝒫_θ`** the distance is `|t - t₀|`, the time along the line. -/
theorem IsConeMap.coneDist_of_rad_eq_zero (h : IsConeMap B x t₀ N Ψ) {ω : S → 𝕄} (hω : B.IsRayDir ω) (z : (insert x (suspCone N) : Set (Susp S))) (hz : rad (Ψ z).2 = 0) : coneDist (B.valQ ω z) = |(Ψ z).1 - t₀| := by
  have h1 := h.value ω hω z
  rw [hz, Real.cos_zero, div_one] at h1
  have h2 := (kStrX_le_one_iff _).1 (h1 ▸ Real.cos_le_one _)
  rw [← h.arccos_eq hω z (by linarith), hz, Real.cos_zero, div_one, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (h.strip z).le]

/-- **The formula of the embedding on a ray.** -/
theorem IsConeMap.exists_form (h : IsConeMap B x t₀ N Ψ) : ∃ (L : Type) (_ : TopologicalSpace L) (Θ : OpenPartialHomeomorph S (BiSusp L)) (ρ : N → ℝ≥0) (j : Susp (BiSusp L) → ParticleSpace θ), N ⊆ Θ.source ∧ Continuous ρ ∧ (∀ q, 0 < ρ q) ∧ IsOpenEmbedding j ∧
    ∀ (q : N) (r : ℝ≥0) (z : (insert x (suspCone N) : Set (Susp S))), (z : Susp S) = Susp.mk ((q : S), r) → Ψ z = j (Susp.mk (Θ q, ρ q * r)) := by
  obtain ⟨L, _, C, Δ, x', Θ, ρ, Φ, j, -, -, -, h1, h2, -, -, h3⟩ := h.form
  obtain ⟨m, m', hm, hb⟩ := h1.bounds
  exact ⟨L, _, Θ, ρ, j, h1.subset, h1.cont, fun q => hm.trans_le (hb q).1, h2.isOpenEmbedding, fun q r z hz => by rw [h3, h1.form q r z hz]⟩

/-- A conical embedding in `e(𝔢(L))` followed by the embedding in `𝒫_θ`. -/
theorem IsConical.isConeMap {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = θ) {x' : Susp (BiSusp L)} (hx' : x' ∈ (Susp.O : Set (Susp (BiSusp L)))) {Θ : OpenPartialHomeomorph S (BiSusp L)}
    {Φ : (insert x (suspCone N) : Set (Susp S)) → Susp (BiSusp L)} (h : IsConical B Δ.liftedSusp x x' N Θ ρ Φ) {j : Susp (BiSusp L) → ParticleSpace θ} (j1 : (Δ.liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j) (j2 : ∀ y ∈ (Susp.O : Set (Susp (BiSusp L))), j y = (t₀, apex))
    (j3 : range j = {w | |w.1 - t₀| < Real.pi ∧ -1 < Real.cos (w.1 - t₀) / Real.cos (rad w.2)}) (j4 : ∀ b z, z ∈ suspCone (Δ.liftedSusp.toSingular.hypPart b) ↔ rad (j z).2 < leafSign b * ((j z).1 - t₀))
    (j5 : ∀ ω, Δ.liftedSusp.IsRayDir ω → ∀ z, Real.cos ((j z).1 - t₀) / Real.cos (rad (j z).2) = kStrX (-(Δ.liftedSusp.valQ ω z)))
    (j6 : ∀ y : BiSusp L, ∃ (a b : ℝ) (φ : AddCircle θ), 0 ≤ b ∧ ∀ r : ℝ≥0, IsRayPt t₀ a b φ r (j (Susp.mk (y, r)))) : IsConeMap B x t₀ N (j ∘ Φ) := by
  refine ⟨⟨L, _, C, Δ, x', Θ, ρ, Φ, j, hp, hC, hx', h, j1, j2, j4, fun _ => rfl⟩, fun z => ?_, fun ω hω z => ?_, fun q hq => ?_⟩
  · exact (j3 ▸ mem_range_self (Φ z) : j (Φ z) ∈ {w : ParticleSpace θ | |w.1 - t₀| < Real.pi ∧ -1 < Real.cos (w.1 - t₀) / Real.cos (rad w.2)}).1
  · obtain ⟨ω', hω'⟩ := LiftedSingularHSStructure.exists_isRayDir Δ.isLiftedSingularHSSurface
    rw [Function.comp_apply, j5 ω' hω', h.value ω hω ω' hω']
  · -- the ray of `q` goes to that of `Θ q`, `r` to `ρ(q) r`
    obtain ⟨a, b, φ, hb, h6⟩ := j6 (Θ q)
    refine ⟨a * ρ ⟨q, hq⟩, b * ρ ⟨q, hq⟩, φ, mul_nonneg hb (ρ ⟨q, hq⟩).2, fun r z hz => ?_⟩
    rw [Function.comp_apply, h.form ⟨q, hq⟩ r z hz]
    obtain ⟨c1, c2, c3, c4⟩ := h6 (ρ ⟨q, hq⟩ * r)
    have hy : (a ^ 2 - b ^ 2) * ((ρ ⟨q, hq⟩ * r : ℝ≥0) : ℝ) ^ 2 = ((a * ρ ⟨q, hq⟩) ^ 2 - (b * ρ ⟨q, hq⟩) ^ 2) * (r : ℝ) ^ 2 := by push_cast; ring
    rw [hy] at c1 c2 c3
    exact ⟨c1, by rw [c2]; push_cast; ring, by rw [c3]; push_cast; ring, c4⟩

end ConeMap

/-! ## 6. The cone about a ray over `ℍ²±(Σ)` -/

section Ray

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {s : S} {b : Bool}

/-- The two poles of `𝔢(L)` are in its two hyperbolic parts. -/
theorem poles_mem_hypPart {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} [Nonempty L] (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) : BiSusp.north L ∈ Δ.suspStructure.hypPart true ∧ BiSusp.south L ∈ Δ.suspStructure.hypPart false :=
  ⟨Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩, Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, HS.neg_mem_hypMinus_iff.2 hp⟩⟩

/-- **The model at a singular `s ∈ ℍ²±(Σ)`**: a lifted isomorphism `φ` of a neighbourhood into `𝔢(L)`, `L` over a point of `ℍ²₊`, every link of `s` at `p̄` with the cone angle of `L`, and `φ s` in the part of the same sign. If the given model is over `ℍ²₋` it is composed with the flip. -/
theorem exists_model_sing (hB : IsLiftedSingularHSSurface S B) (hs : s ∈ B.toSingular.hypPart b) (hsB : s ∈ B.sing) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)), C.pt ∈ HS.piece 2 .hypPlus ∧ s ∈ φ.source ∧ B.IsLiftedIso Δ.liftedSusp φ ∧ φ s ∈ Δ.liftedSusp.toSingular.hypPart b ∧
      ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'), B.toSingular.IsApexLink s C' → C'.coneAngle = C.coneAngle := by
  -- the points of the links at `p̄` are in the piece of the sign `b`
  have hpiece : ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'), B.toSingular.IsApexLink s C' → C'.pt ∈ HS.piece 2 (hypPiece b) := by
    rcases hs with h | h
    · exact absurd hsB (B.toSingular.regPiece_subset_compl_sing _ h)
    · exact (SingularHSStructure.mem_singPiece_iff_forall.1 h).2
  -- the case of a model over `ℍ²₊`
  have key : ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (φ : OpenPartialHomeomorph S (BiSusp L)), C.pt ∈ HS.piece 2 .hypPlus → s ∈ φ.source → B.IsLiftedIso Δ.liftedSusp φ → φ s ∈ Δ.liftedSusp.toSingular.hypPart b ∧
      ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'), B.toSingular.IsApexLink s C' → C'.coneAngle = C.coneAngle := fun L _ C Δ φ hp hsφ hφ => by
    haveI := C.nonempty
    have hi : B.toSingular.IsIso Δ.suspStructure φ := by rw [← Δ.toSingular_liftedSusp]; exact hφ.isIso
    obtain ⟨hN, hS⟩ := poles_mem_hypPart Δ hp
    rw [Δ.toSingular_liftedSusp]
    have hdisj : ∀ {σ : HS 2}, σ ∈ HS.piece 2 .hypPlus → σ ∈ HS.piece 2 .hypMinus → False := fun {σ} h1 h2 => by
      have h1 : 0 < (σ : 𝕄).1 := h1.1
      have h2 : 0 < -(σ : 𝕄).1 := h2.1
      linarith
    rcases (hφ.1 s hsφ).2 hsB with h0 | h0
    · have hl : B.toSingular.IsApexLink s C := ⟨Δ, φ, hsφ, hi, h0⟩
      refine ⟨?_, fun L' _ C' h' => h'.coneAngle_eq hl (minkQ_lt_zero_of_mem_hypPiece (b := true) hp)⟩
      cases b
      · exact (hdisj hp (hpiece _ _ _ hl)).elim
      · rw [BiSusp.eq_north_of_ht h0]; exact hN
    · have hl := SingularHSStructure.isApexLink_antipode_of_south Δ hsφ hi (BiSusp.eq_south_of_ht h0)
      refine ⟨?_, fun L' _ C' h' => (h'.coneAngle_eq hl (minkQ_lt_zero_of_mem_hypPiece (hpiece _ _ _ hl))).trans C.coneAngle_antipode⟩
      cases b
      · rw [BiSusp.eq_south_of_ht h0]; exact hS
      · exact (hdisj (hpiece _ _ _ hl) (HS.neg_mem_hypMinus_iff.2 hp)).elim
  obtain ⟨L, _, C, Δ, φ, hsφ, hφ⟩ := hB.2.2 s hsB
  haveI := C.nonempty
  by_cases hp : C.pt ∈ HS.piece 2 .hypPlus
  · obtain ⟨h1, h2⟩ := key L _ C Δ φ hp hsφ hφ
    exact ⟨L, _, C, Δ, φ, hp, hsφ, hφ, h1, h2⟩
  · have hi : B.toSingular.IsIso Δ.suspStructure φ := by rw [← Δ.toSingular_liftedSusp]; exact hφ.isIso
    have hp' : C.antipode.pt ∈ HS.piece 2 .hypPlus := by
      rcases (hφ.1 s hsφ).2 hsB with h0 | h0
      · have := hpiece _ _ _ (⟨Δ, φ, hsφ, hi, h0⟩ : B.toSingular.IsApexLink s C)
        cases b
        · exact neg_mem_hypPlus_iff'.2 this
        · exact absurd this hp
      · have := hpiece _ _ _ (SingularHSStructure.isApexLink_antipode_of_south Δ hsφ hi (BiSusp.eq_south_of_ht h0))
        cases b
        · exact absurd (HS.neg_mem_hypMinus_iff.1 this) hp
        · exact this
    have h3 := isLiftedIso_trans hφ Δ.isLiftedIso_flip
    have h4 : s ∈ (φ.trans (BiSusp.flip (S := L)).toOpenPartialHomeomorph).source := by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hsφ, trivial⟩
    obtain ⟨h1, h2⟩ := key L _ C.antipode Δ.antipode _ hp' h4 h3
    exact ⟨L, _, C.antipode, Δ.antipode, _, hp', h4, h3, h1, h2⟩

/-- **The model at a regular `s ∈ ℍ²±(Σ)`**: an isomorphism of record `Θ` of a neighbourhood into `𝔢(L)` off the poles, `L` of cone angle `2π` over a point of `ℍ²₊`. -/
theorem exists_model_reg (hs : s ∈ B.toSingular.hypPart b) (hsB : s ∉ B.sing) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (Θ : OpenPartialHomeomorph S (BiSusp L)), C.pt ∈ HS.piece 2 .hypPlus ∧ C.coneAngle = 2 * Real.pi ∧ s ∈ Θ.source ∧ (∀ y ∈ Θ.source, y ∉ B.sing) ∧ B.toSingular.IsIso Δ.liftedSusp.toSingular Θ ∧ Θ s ∈ Δ.liftedSusp.toSingular.hypPart b := by
  obtain ⟨L, _, C, h1, h2, -⟩ := exists_elliptic_coneAngle (p := HS.pole 2) (minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus) Real.two_pi_pos
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  have hp : C.pt ∈ HS.piece 2 .hypPlus := h1 ▸ HS.pole_mem_hypPlus
  obtain ⟨hN, hS⟩ := poles_mem_hypPart Δ hp
  rw [← Δ.toSingular_liftedSusp] at hN hS
  obtain ⟨y, hyP, hy⟩ := (BiSusp.dense_compl_poles (S := L)).inter_open_nonempty _ (Δ.liftedSusp.toSingular.isOpen_hypPart b) (by cases b; exacts [⟨_, hS⟩, ⟨_, hN⟩])
  obtain ⟨e, he, hse⟩ := B.toSingular.exists_chart (x := s) hsB
  obtain ⟨e', he', hye⟩ := Δ.liftedSusp.toSingular.exists_chart (x := y) hy
  have k1 : e s ∈ HS.piece 2 (hypPiece b) := (SingularHSStructure.mem_regPiece_iff.1 (hs.resolve_right fun h => hsB (B.toSingular.singPiece_subset_sing _ h))).2 e he hse
  have k2 : e' y ∈ HS.piece 2 (hypPiece b) := (SingularHSStructure.mem_regPiece_iff.1 (hyP.resolve_right fun h => hy (Δ.liftedSusp.toSingular.singPiece_subset_sing _ h))).2 e' he' hye
  obtain ⟨A₁, -, g1⟩ := HS.exists_smul_base le_rfl k1
  obtain ⟨A₂, -, g2⟩ := HS.exists_smul_base le_rfl k2
  have hg : (A₂ * A₁⁻¹) • e s = e' y := by rw [mul_smul, ← g1, inv_smul_smul, g2]
  have hsrc : ∀ q, q ∈ ((e.trans (Homeomorph.smul (A₂ * A₁⁻¹)).toOpenPartialHomeomorph).trans e'.symm).source ↔ q ∈ e.source ∧ (A₂ * A₁⁻¹) • e q ∈ e'.target := fun q => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, trivial⟩, h.2⟩⟩
  refine ⟨L, _, C, Δ, (e.trans (Homeomorph.smul (A₂ * A₁⁻¹)).toOpenPartialHomeomorph).trans e'.symm, hp, h2, (hsrc s).2 ⟨hse, hg ▸ e'.map_source hye⟩, fun q hq => ?_, isIso_of_chart (A := B.toSingular.toChart) (A' := Δ.liftedSusp.toSingular.toChart) he he' _, ?_⟩
  · exact notMem_sing (A := B.toSingular.toChart) he ((hsrc q).1 hq).1
  · show e'.symm ((A₂ * A₁⁻¹) • e s) ∈ _
    rw [hg, e'.left_inv hye]; exact hyP

/-- **The local model**, singular or not, with the conical embeddings of the small neighbourhoods. -/
theorem exists_model [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) (hs : s ∈ B.toSingular.hypPart b) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.pt ∈ HS.piece 2 .hypPlus ∧ (s ∉ B.sing → C.coneAngle = 2 * Real.pi) ∧ (∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'), B.toSingular.IsApexLink s C' → C'.coneAngle = C.coneAngle) ∧
      ∀ x' ∈ (Susp.O : Set (Susp (BiSusp L))), ∀ W, IsOpen W → s ∈ W → ∃ (N : Set S) (Θ : OpenPartialHomeomorph S (BiSusp L)) (ρ : N → ℝ≥0) (Φ : _), s ∈ N ∧ N ⊆ W ∧ (∀ q ∈ N, Θ q ∈ Δ.liftedSusp.toSingular.hypPart b) ∧ IsConical B Δ.liftedSusp x x' N Θ ρ Φ := by
  by_cases hsB : s ∈ B.sing
  · obtain ⟨L, _, C, Δ, φ, hp, h1, h2, h3, h4⟩ := exists_model_sing hB hs hsB
    refine ⟨L, _, C, Δ, hp, fun h => absurd hsB h, h4, fun x' hx' W hW hsW => ?_⟩
    have ho : IsOpen (φ.source ∩ φ ⁻¹' Δ.liftedSusp.toSingular.hypPart b ∩ W) := (φ.isOpen_inter_preimage (Δ.liftedSusp.toSingular.isOpen_hypPart b)).inter hW
    obtain ⟨Φ, hΦ⟩ := exists_conical_of_isLiftedIso hB Δ.isLiftedSingularHSSurface h2 ho ⟨s, ⟨h1, h3⟩, hsW⟩ (fun q hq => hq.1.1) hx hx'
    exact ⟨_, φ, _, Φ, ⟨⟨h1, h3⟩, hsW⟩, fun q hq => hq.2, fun q hq => hq.1.2, hΦ⟩
  · obtain ⟨L, _, C, Δ, Θ, hp, h0, h1, h2, h3, h4⟩ := exists_model_reg hs hsB
    refine ⟨L, _, C, Δ, hp, fun _ => h0, fun L' _ C' h' => absurd h'.mem_sing hsB, fun x' hx' W hW hsW => ?_⟩
    haveI := hB.1.t2Space
    have ho : IsOpen (Θ.source ∩ Θ ⁻¹' Δ.liftedSusp.toSingular.hypPart b ∩ W) := (Θ.isOpen_inter_preimage (Δ.liftedSusp.toSingular.isOpen_hypPart b)).inter hW
    have hsub : ∀ q ∈ (Θ.restrOpen _ ho).source, q ∈ Θ.source ∧ Θ q ∈ Δ.liftedSusp.toSingular.hypPart b ∧ q ∈ W := fun q hq => ⟨hq.1, hq.2.1.2, hq.2.2⟩
    obtain ⟨N, ρ, Φ, n1, n2⟩ := exists_conical_of_isIso (Θ := Θ.restrOpen _ ho) (K := {s}) hB Δ.isLiftedSingularHSSurface ⟨fun q hq => h3.1 q (hsub q hq).1, fun q hq => h3.2 q (hsub q hq).1⟩ (fun q hq => h2 q (hsub q hq).1) isClosed_singleton (singleton_nonempty s)
      (singleton_subset_iff.2 ⟨h1, ⟨h1, h4⟩, hsW⟩) hx hx'
    exact ⟨N, _, ρ, Φ, n1 rfl, fun q hq => (hsub q (n2.subset hq)).2.2, fun q hq => (hsub q (n2.subset hq)).2.1, n2.isOpen, fun q hq => (hsub q (n2.subset hq)).1, h3, n2.cont, n2.bounds, n2.emb, n2.vertex, n2.range_eq, n2.form, n2.value⟩

/-- **(1) The cone about a ray over `ℍ²±(Σ)`.** `Σ` a compact lifted singular HS-surface, `x` the vertex of `e(Σ)`, `s ∈ ℍ²₊(Σ)` (`b = true`) or `ℍ²₋(Σ)`, singular or not. Then `α` being the cone angle at `s`, that of every link of `s`, and `2π` if `s` is regular, for every `t₀` and in every neighbourhood `W` of `s` there are an open `V ∋ s` of `ℍ²±(Σ)` and an embedding of record `Ψ` of `{x} ∪ e(V)` in `𝒫_α`, `x ↦ (t₀, c)`,
which off `x` is an isomorphism of record from the open `e(V)` onto an open part of `{t - t₀ > σ}`, respectively of `{t₀ - t > σ}`, is conical, and has `cos (t - t₀) / cos σ = X(-Q)` (`IsConeMap`): it keeps the distance to the vertex. -/
theorem exists_cone_chart [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) (hs : s ∈ B.toSingular.hypPart b) :
    ∃ (α : ℝ) (h0 : 0 < α), haveI : Fact (0 < α) := ⟨h0⟩
      (s ∉ B.sing → α = 2 * Real.pi) ∧ (∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), B.toSingular.IsApexLink s C → C.coneAngle = α) ∧
      ∀ (t₀ : ℝ) (W : Set S), IsOpen W → s ∈ W → ∃ (V : Set S) (Ψ : (insert x (suspCone V) : Set (Susp S)) → ParticleSpace α), IsOpen V ∧ s ∈ V ∧ V ⊆ W ∧ V ⊆ B.toSingular.hypPart b ∧
        IsEmbeddingOn (B.kSuspStructure (-1)) (insert x (suspCone V)) (particleStructure α) Ψ ∧ Ψ ⟨x, mem_insert _ _⟩ = (t₀, apex) ∧ IsConeMap B x t₀ V Ψ ∧
        ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace α), Θ.source = suspCone V ∧ Θ.target ⊆ {w | rad w.2 < leafSign b * (w.1 - t₀)} ∧ (∀ z : (insert x (suspCone V) : Set (Susp S)), (z : Susp S) ≠ x → Θ z = Ψ z) ∧ (B.kSuspStructure (-1)).IsIso (particleStructure α) Θ := by
  obtain ⟨L, _, C, Δ, hp, h1, h2, h3⟩ := exists_model hB hx hs
  have h0 : 0 < C.coneAngle := C.coneAngle_pos_of_timelike (minkQ_lt_zero_of_mem_hypPiece (b := true) hp)
  haveI : Fact (0 < C.coneAngle) := ⟨h0⟩
  haveI := C.nonempty
  refine ⟨C.coneAngle, h0, h1, h2, fun t₀ W hW hsW => ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x' : Susp (BiSusp L), x' ∈ (Susp.O : Set (Susp (BiSusp L))) := ⟨Δ.suspPt ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), 0), rfl⟩
  obtain ⟨N, Θ, ρ, Φ, n1, n2, n3, hΦ⟩ := h3 x' hx' (W ∩ B.toSingular.hypPart b) (hW.inter (B.toSingular.isOpen_hypPart b)) ⟨hsW, hs⟩
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := exists_particle_embedding_value Δ hp rfl t₀
  have hemb := hΦ.emb.comp j1
  have hinj := hemb.embedding.injective
  have hv : (j ∘ Φ) ⟨x, mem_insert _ _⟩ = (t₀, apex) := by rw [Function.comp_apply, hΦ.vertex]; exact j2 _ hx'
  have ho : IsOpen ((j ∘ Φ) '' {z | (z : Susp S) ≠ x}) := by rw [image_comp]; exact j1.isOpenEmbedding.isOpenMap _ (hΦ.isOpen_image hx')
  have hne : ∀ z : (insert x (suspCone N) : Set (Susp S)), (z : Susp S) ≠ x ↔ (z : Susp S) ∈ suspCone N := fun z => ⟨fun h => z.2.resolve_left h, fun h h' => notMem_suspCone_of_mem_O hx N (h' ▸ h)⟩
  obtain ⟨Ξ, e1, e2, e3, e4⟩ := hemb.exists_isIso (SurgeryKey.isOpen_suspCone hΦ.isOpen) ho (subset_insert _ _) (image_subset_range _ _) (fun z => by rw [hinj.mem_set_image]; exact hne z) ⟨_, (s, 1), ⟨n1, mem_Ioi.2 one_pos⟩, rfl⟩
  refine ⟨N, j ∘ Φ, hΦ.isOpen, n1, fun q hq => (n2 hq).1, fun q hq => (n2 hq).2, hemb, hv, hΦ.isConeMap hp rfl hx' j1 j2 j3 j4 j5 j6, Ξ, e1, ?_, fun z hz => e3 z ((hne z).1 hz), e4⟩
  rw [e2, image_comp, hΦ.image_ne hx']
  rintro _ ⟨y, ⟨⟨_, r⟩, ⟨⟨q, hq, rfl⟩, hr⟩, rfl⟩, rfl⟩
  exact (j4 b _).1 ⟨_, ⟨n3 q hq, hr⟩, rfl⟩

end Ray

/-! ## 7. The collar, conical and with the value -/

section Main

universe u

variable {S : Type u} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {T Hm Hp Cm Cp : Set S} {f : GTilde} {x : Susp S} {θ : ℝ}

/-- **Conical collars that keep the distance to the vertex exist**: `GX.AnnulusCollar.exists_keyCollar` with `IsConeMap` for the same `Ψ`. -/
theorem exists_keyCollar_value [Fact (0 < θ)] (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hP : Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp)
    (hf : HasHolonomy B.toSingular Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) (hx : x ∈ (Susp.O : Set (Susp S))) (t₀ : ℝ) :
    ∃ (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ), closure T ⊆ N ∧ IsKeyCollar B x t₀ N Ψ ∧ IsConeMap B x t₀ N Ψ := by
  obtain ⟨-, -, ⟨L, _, C, ⟨Δ⟩, hp, hC⟩, -⟩ := iso_suspension hA hP hf he hθ
  haveI := C.nonempty
  obtain ⟨T', Hm', Hp', Cm', Cp', hP', ⟨φ, hφ⟩, hext⟩ := iso_suspension_collar hA hP hf he hθ C Δ hp hC
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hext φ hφ
  have hA' := isRegularSphere_susp Δ hp
  rw [← Δ.toSingular_liftedSusp] at hP' h4 h6 h8 hA'
  have hB' := Δ.isLiftedSingularHSSurface
  haveI := hA.surface.1.t2Space
  haveI := hA'.surface.1.t2Space
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  have H := (hA.annulus hP).1
  have hne : T.Nonempty := by obtain ⟨p, hp, rfl⟩ := H.region; exact ⟨p, mem_connectedComponentIn hp⟩
  set x' : Susp (BiSusp L) := Δ.suspPt ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), 0) with hx'
  have hx' : x' ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  obtain ⟨N, ρ, Φ, n2, hΦ⟩ := exists_conical_of_isIso hB hB' h4 h5 isClosed_closure hne.closure h1 hx hx'
  obtain ⟨n1, n3, -, -, ⟨m, m', hm, hb⟩, k1, k3, k2, k4, -⟩ := id hΦ
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := exists_particle_embedding_value Δ hp hC t₀
  have hjo := j1.isOpenEmbedding
  -- the hyperbolic parts correspond
  have side : ∀ b (z : (insert x (suspCone N) : Set (Susp S))), Φ z ∈ suspCone (Δ.liftedSusp.toSingular.hypPart b) ↔ (z : Susp S) ∈ suspCone (B.toSingular.hypPart b) := fun b z => by
    by_cases hz : (z : Susp S) = x
    · obtain rfl : z = ⟨x, mem_insert _ _⟩ := Subtype.ext hz
      rw [k3]
      exact iff_of_false (notMem_suspCone_of_mem_O hx' _) (notMem_suspCone_of_mem_O hx _)
    · obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, hqz⟩ := z.2.resolve_left hz
      have hq : q ∈ N := hq
      have hr : 0 < r := hr
      rw [k4 ⟨q, hq⟩ r z hqz.symm, ← hqz, LiftedSingularHSStructure.mem_suspCone_iff, LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos (q := (Θ q, _)) (mul_pos (hm.trans_le (hb _).1) hr), Susp.dir_mk_of_pos hr]
      refine and_congr (iff_of_true (mul_pos (hm.trans_le (hb _).1) hr) hr) ?_
      have h9 := h5 q (n3 hq)
      have h10 : Θ q ∉ Δ.liftedSusp.toSingular.sing := h6 _ (Θ.map_source (n3 hq))
      constructor
      · rintro (h | h)
        · exact Or.inl ((h8 q (n3 hq) _).1 h)
        · exact absurd (Δ.liftedSusp.toSingular.singPiece_subset_sing _ h) h10
      · rintro (h | h)
        · exact Or.inl ((h8 q (n3 hq) _).2 h)
        · exact absurd (B.toSingular.singPiece_subset_sing _ h) h9
  have hoff' : ∀ y, |(j y).1 - t₀| ≤ rad (j y).2 → y ∈ insert x' (suspCone (Θ '' N)) := fun y hy => by
    have h9 : y ∈ offFutures Δ.liftedSusp x' := by
      rw [offFutures, LiftedSingularHSStructure.ownChronFuture_vertex hB' hx', LiftedSingularHSStructure.ownChronPast_vertex hB' hx', mem_compl_iff, mem_union, j4, j4]
      obtain ⟨a1, a2⟩ := abs_le.1 hy
      rintro (h | h)
      · have h : rad (j y).2 < 1 * ((j y).1 - t₀) := h
        linarith
      · have h : rad (j y).2 < (-1) * ((j y).1 - t₀) := h
        linarith
    rw [offFutures_eq hB' hA' hP' hx'] at h9
    refine h9.imp id ?_
    rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩
    refine ⟨(q, r), ⟨⟨φ.symm ⟨q, hq⟩, n2 (φ.symm _).2, ?_⟩, hr⟩, rfl⟩
    rw [h3, φ.apply_symm_apply]
  refine ⟨N, j ∘ Φ, n2, ⟨n1, fun q hq => h5 q (n3 hq), ?_, k1.comp j1, fun z hz => ?_, fun z => ?_, fun z => ?_, fun w hw => ?_, ?_⟩, hΦ.isConeMap hp hC hx' j1 j2 j3 j4 j5 j6⟩
  · rw [offFutures_eq hB hA hP hx]
    exact insert_subset_insert (image_mono (prod_mono n2 subset_rfl))
  · obtain rfl : z = ⟨x, mem_insert _ _⟩ := Subtype.ext hz
    rw [Function.comp_apply, k3]; exact j2 _ hx'
  · rw [LiftedSingularHSStructure.ownChronFuture_vertex hB hx, ← side true, j4]
    show _ ↔ _ < 1 * _
    rw [one_mul]; rfl
  · rw [LiftedSingularHSStructure.ownChronPast_vertex hB hx, ← side false, j4]
    show _ ↔ _ < (-1) * _
    rw [neg_one_mul, neg_sub]; rfl
  · have hw : |w.1 - t₀| ≤ rad w.2 := not_lt.1 hw
    have hπ := Real.pi_pos
    have h6 := rad_lt w.2
    obtain ⟨y, rfl⟩ : w ∈ range j := by
      rw [j3]
      have h7 : 0 ≤ Real.cos (w.1 - t₀) := by
        rw [← Real.cos_abs]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (w.1 - t₀)], by linarith⟩
      have h8 : 0 < Real.cos (rad w.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg w.2], h6⟩
      exact ⟨by linarith, by linarith [div_nonneg h7 h8.le]⟩
    obtain ⟨z, rfl⟩ : y ∈ range Φ := k2 ▸ hoff' y hw
    exact ⟨z, rfl⟩
  · rw [image_comp]; exact hjo.isOpenMap _ (hΦ.isOpen_image hx')

/-- **(2) The collar of `bbslem:surgery_key`, once more**: the statement of `GX.AnnulusCollar.surgery_key_collar`, every clause kept, and for the same `Ψ` one more, `IsConeMap`: `Ψ [q, r] = j [Θ q, ρ(q) r]`, and `cos (t - t₀) / cos σ = X(-Q)` on all of `{x} ∪ e(N)`, the function of `exists_cone_chart`. -/
theorem surgery_key_collar_value {A : SingularHSStructure S} (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) (hf : HasHolonomy A Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A → IsLiftedSingularHSSurface S B → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ t₀ : ℝ,
        (∃ (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ), closure T ⊆ N ∧ IsKeyCollar B x t₀ N Ψ ∧ IsConeMap B x t₀ N Ψ ∧
          (∃ Φ : offFutures B x → ParticleSpace θ, IsKeyEmbedding B x t₀ Φ ∧ ∀ (z : Susp S) (hz : z ∈ offFutures B x) (hz' : z ∈ insert x (suspCone N)), Ψ ⟨z, hz'⟩ = Φ ⟨z, hz⟩) ∧
          ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), Θ.source = suspCone N ∧ offFutures B x \ {x} ⊆ Θ.source ∧ (particleCones θ t₀)ᶜ \ {(t₀, apex)} ⊆ Θ.target ∧ (t₀, apex) ∉ Θ.target ∧
            (∀ z : (insert x (suspCone N) : Set (Susp S)), (z : Susp S) ≠ x → Θ z = Ψ z) ∧ (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ ∧ ∀ z ∈ Θ.source, Θ z ∈ (particleCones θ t₀)ᶜ ↔ z ∈ offFutures B x) ∧
        ∀ Φ : offFutures B x → ParticleSpace θ, IsKeyEmbedding B x t₀ Φ →
          ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), offFutures B x \ {x} ⊆ Θ.source ∧ x ∉ Θ.source ∧ (particleCones θ t₀)ᶜ \ {(t₀, apex)} ⊆ Θ.target ∧ (t₀, apex) ∉ Θ.target ∧ (∀ z : offFutures B x, (z : Susp S) ≠ x → Θ z = Φ z) ∧
            (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ ∧ (∀ z ∈ Θ.source, z ∉ (B.kSuspStructure (-1)).sing) ∧ ∀ z ∈ Θ.source, Θ z ∈ (particleCones θ t₀)ᶜ ↔ z ∈ offFutures B x := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  obtain ⟨h0, -⟩ := iso_suspension hA hP hf he hθ
  refine ⟨hA.surface.exists_lifted, h0, ?_⟩
  haveI : Fact (0 < θ) := ⟨h0⟩
  rintro B rfl hB x hx t₀
  obtain ⟨N, Ψ, h1, h2, h2'⟩ := exists_keyCollar_value hB hA hP hf he hθ hx t₀
  have H := (hA.annulus hP).1
  have hne : N.Nonempty := by obtain ⟨p, hp, h3⟩ := H.region; exact ⟨p, h1 (subset_closure (h3 ▸ mem_connectedComponentIn hp))⟩
  exact ⟨⟨N, Ψ, h1, h2, h2', ⟨_, h2.isKeyEmbedding hB hA hx, fun _ _ _ => rfl⟩, h2.exists_isIso hx hne⟩, fun Φ hΦ => exists_extension_of_keyEmbedding hΦ hB hA hx⟩

/-- **Instance**, every `θ > 0`: a surface `Σ = (S, B)` with three singular points, the one of `GX.AnnulusCollar.instance_collar`, with all the hypotheses of `surgery_key_collar_value` and of `exists_cone_chart` at once; its three singular points are in `ℍ²₊(Σ) ∪ ℍ²₋(Σ)`, and there are regular points in both. The conclusions: a collar, and a cone about every ray over `ℍ²±(Σ)`. -/
theorem instance_cone_value {θ : ℝ} (hθ : 0 < θ) : haveI : Fact (0 < θ) := ⟨hθ⟩
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (T Hm Hp Cm Cp : Set S) (f : GTilde) (x : Susp S), CompactSpace S ∧ IsLiftedSingularHSSurface S B ∧ IsRegularSphere B.toSingular ∧ Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp ∧ HasHolonomy B.toSingular Cp f ∧
      (GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) ∧ GTilde.angle f = θ ∧ x ∈ (Susp.O : Set (Susp S)) ∧ (∃ ω, B.IsRayDir ω) ∧ (∃ a₁ ∈ B.sing, ∃ a₂ ∈ B.sing, ∃ a₃ ∈ B.sing, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧ (∀ a ∈ B.sing, ∃ b, a ∈ B.toSingular.hypPart b) ∧ (∀ b, ∃ s ∈ B.toSingular.hypPart b, s ∉ B.sing) ∧
      (∃ (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ), closure T ⊆ N ∧ IsKeyCollar B x 0 N Ψ ∧ IsConeMap B x 0 N Ψ) ∧
      ∀ b, ∀ s ∈ B.toSingular.hypPart b, ∃ (α : ℝ) (h0 : 0 < α), haveI : Fact (0 < α) := ⟨h0⟩
        ∃ (V : Set S) (Ψ : (insert x (suspCone V) : Set (Susp S)) → ParticleSpace α), IsOpen V ∧ s ∈ V ∧ V ⊆ B.toSingular.hypPart b ∧ IsConeMap B x 0 V Ψ := by
  haveI : Fact (0 < θ) := ⟨hθ⟩
  obtain ⟨S, _, B, T, Hm, Hp, Cm, Cp, f, x, hB, hA, hP, hf, he, ha, hx, h3, -⟩ := instance_collar hθ
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  refine ⟨S, inferInstance, B, T, Hm, Hp, Cm, Cp, f, x, inferInstance, hB, hA, hP, hf, he, ha, hx, LiftedSingularHSStructure.exists_isRayDir hB, h3, fun a h => ?_, fun b => ?_, exists_keyCollar_value hB hA hP hf he ha hx 0, fun b s hs => ?_⟩
  · obtain ⟨b, hb⟩ := hA.timelike a h
    exact ⟨b, Or.inr hb⟩
  · have hne : (B.toSingular.hypPart b).Nonempty := by
      cases b
      · obtain ⟨p, hp, -⟩ : Hm ∈ B.toSingular.hypRegions false := by rw [hP.past]; rfl
        exact ⟨p, hp⟩
      · obtain ⟨p, hp, -⟩ : Hp ∈ B.toSingular.hypRegions true := by rw [hP.future]; rfl
        exact ⟨p, hp⟩
    exact (dense_compl_sing hB).inter_open_nonempty _ (B.toSingular.isOpen_hypPart b) hne
  · obtain ⟨α, h0, -, -, h⟩ := exists_cone_chart hB hx hs
    obtain ⟨V, Ψ, v1, v2, -, v3, -, -, v4, -⟩ := h 0 univ isOpen_univ trivial
    exact ⟨α, h0, V, Ψ, v1, v2, v3, v4⟩

end Main

end GX.ConeValue
