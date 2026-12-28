import GX.BBS.HSAnnulusIso
import GX.BBS.VertexGermSuspension
import GX.BBS.VertexOwnFutures
import GX.BBS.AdSTachyonLine
import GX.Lorentz.LineStaticCausal
import GX.Lorentz.HypConeSurface

/-!
# The key lemma of the surgery (BBS § 7.2): for a causally regular HS-sphere `Σ` with elliptic singularities only, `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))` embeds in the model `𝒫_θ` of a massive particle

* **`bbslem:surgery_key`** — `colI_v1.tex:2950` — `surgery_key`, in the readings of record DEC-330, DEC-331, DEC-335.

Research target `T-bbs-s7-surgery-key` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N67 § 4; DEC-284); `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms only.

> Let $\Sigma$ be a causally regular HS-sphere containing only elliptic singularities.
> Suppose that the circle of photons $C_+$ bounding the future hyperbolic part
> of $\Sigma$ carries an elliptic structure of angle $\theta$.
> Then $e(\Sigma)\setminus (I^+(p_0)\cup I^-(p_0))$ embeds in $\mathcal P_\theta$
> ($p_0$ denotes the interaction point of $e(\Sigma)$). (l.2951–2956)
>
> Glue $P_1$ to $P_2$ by the elliptic isometry of $\uAdS_3$ fixing $c$ pointwise. (l.1149–1150, `𝒫_θ`)

## Main declarations

* **The lemma** `surgery_key`: every hypothesis is on `Σ`. The set is `{p₀} ∪ e(closure T)`, `T` the de Sitter region, and for every point `p` of the line of `𝒫_θ`, of any time `t₀` (written `(t₀, c)`), there is `Φ : e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀)) → 𝒫_θ`, `p₀ ↦ p`, `IsEmbeddingOn`, with image `{|t − t₀| ≤ σ}`; on the open part `e(T)` it is an isomorphism of record onto an open set.
  `exists_embedding_particle`: the form for one lifted structure.
* **« Embeds »** `IsEmbeddingOn A K A' Φ`: a topological embedding of the subset `K`, matching the singular sets, which near every point of `K` that has a chart is, in every pair of charts, the restriction of one element of `G_κ`. `mem_sing_iff_eq_vertex`: only `p₀` has no chart.
* **`𝒫_θ`** `ParticleSpace θ = ℝ × H_θ`, `particleStructure θ`, every `θ > 0`: coordinates `(t, [σ, φ])`, `φ ∈ ℝ/θℤ`, the line `c` is `σ = 0`. It is the wedge of angle `θ` with its two faces glued by the rotation about `c`: `isQuotientMap_wedge`, `wedge_eq_iff`, `wedge_reads`, `lineRot_smul_adsPolar`.
  It is a singular AdS spacetime of record (`isSingularAdSSpacetime_particle`), a particle structure (`isParticleStructure_particle`), and every point of its line has the link `𝔢(L)`, for every circle `L` of cone angle `θ` over a point of `ℍ²₊` (`isSingLinePointVia_particle`).
* **`Σ_θ = 𝔢(L)`** (l.2966). `exists_embedding_susp`: `Φ` with values in `e(𝔢(L))`, for every such `L`, vertex to vertex, onto the complement of `I^±` of the vertex. `exists_particle_embedding_at`: `e(𝔢(L))` is isometric to the open part `{|t − t₀| < π, cos (t − t₀) / cos σ > −1}` of `𝒫_θ`, the analogue of `E(p)` (l.637–638), its vertex to `(t₀, c)`.
* **Instance** `instance_elliptic_circle`: every `θ > 0`.

## The proof

`GX.AnnulusIso.iso_suspension` gives `φ : closure T ≃ₜ closure T'`, `T'` the de Sitter region of `𝔢(L)`, one element of `SO₀(1,2)` in the charts near each point, the circles of photons included. On lifts it has a continuous factor `ρ`, between two positive constants since `closure T` is compact (`exists_radius`), so that `[s, r] ↦ [φ s, ρ(s) r]` is a homeomorphism up to `p₀` (`exists_partial_susp`) and reads as `diag(1, G)` in the cone charts (`partial_susp_reads`).
Then `e(𝔢(L)) → 𝒫_θ` sends a vector to the point of `ũAdS₃` over it, its direction being read in `ℝ/θℤ` through the angle of the developing data. The printed proof shows that `d : D̃ → d̃S₂` is proper (l.2971–3011); neither `d` nor properness of `d` is used here, and nothing is claimed on that argument.

## Hypothesis checklist

| BBS | here |
|---|---|
| « causally regular HS-sphere » (l.2951) | ✓ `IsRegularSphere`: `surface`, `causal`, `sphere`, `regular` (DEC-330 (b), case (1) of l.2180–2182); positivity is not asked |
| « containing only elliptic singularities » (l.2951–2952) | ✓ `timelike`: every singular point has a link at a point of `ℍ²±` (l.1487), any cone angle |
| « the circle of photons `C₊` bounding the future hyperbolic part » (l.2953) | ✓ `Cp` of `GX.Thierry.RegularPicture`, `frontier Hp = Cp` |
| « carries an elliptic structure of angle `θ` » (l.2953–2954) | ⚠ a lifted holonomy in the charts is elliptic or central, of real angle `θ`; `θ ∈ 2πℤ` is thus included (l.693–694; DEC-335 (c)). `θ > 0` is proved |
| `e(Σ)`, `p₀` | ✓ `kSuspStructure (−1)` of any lifted structure `B` of `Σ`; they exist (first clause) |
| « `I⁺(p₀) ∪ I⁻(p₀)` » (l.2955) | ⚠ `offFutures`: the time-like curves of `e(Σ)` itself, DEC-331 (a) |
| `𝒫_θ` (l.2827; l.1142–1159) | ✓ `particleStructure θ`, `θ > 2π` included (l.1157–1159); DEC-335 (b), SCOPE (b) |
| « embeds » (l.2955) | ⚠ `IsEmbeddingOn` (DEC-335 (a)), SCOPE (d); stronger than a topological embedding: `p₀` goes to the line, the image is given |

## SCOPE (disclosed)

* **(a) l.2961–2963.** `e(D)`, `D` the de Sitter part, is there said to be the complement of `I⁺(p₀) ∪ I⁻(p₀)`. The complement is `{p₀} ∪ e(closure D)` (`offFutures_eq`): the light cone, over `C₋ ∪ C₊`, is in it. The printed `e(D)` contains `p₀` by l.630–636, the Lean `suspCone D` does not. The lemma is proved with the light cone.
* **(b) `𝒫_θ`.** The time and `σ` are those of the conformal static model, `H_θ` the cone of angle `θ` over the hemisphere (`GX.SphHemiCone`), so that `c` is complete. The gluing isometry is read in `G₋₁`, through the charts. That `φ` constant is a totally geodesic time-like half-plane bounded by `c`, and that the angle of l.1146–1149 is the difference of the `φ`, are read off `adsPolar` and not stated as theorems. At `θ = 2π` the line is still declared singular, as DEC-252 (d) allows.
* **(c) The image.** `{|t − t₀| ≤ σ}` is the complement of the future and the past of `p` for the static causality (`static_offFutures`); that this is the causality of the curves of record of `𝒫_θ` is not stated.
* **(d) At `p₀`**, which has no chart, « embeds » says: continuity in both directions, and singular to singular. « Isometric » is read in charts, no metric is written.
* **(e) The instance** is a suspension `𝔢(L)`, for which `p₀` is not an interaction: one singular line passes through it. No surface with three singular points and all the hypotheses is built here; for every `θ > 0` one is in `GX.SurgeryExample.instance_three_lines`, its third singular point being a regular point declared singular. The one of the text (l.2844–2848), with three genuine particles, is `GX.HSTri.HSTriangle` (GX/Lorentz/HSTriangle.lean), for every `θ ∈ ]0, 2π[`: `HSTriangle.isKeySphere`.
* **(f) Not stated:** uniqueness of `Φ`; the corollary l.3042–3050.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Sections 1 and 2 start from a source compiled in the audit of T-bbs-ds-annulus-iso.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal
open GX.AnnulusIso GX.DeSitterSide GX.EndsProjective

namespace GX.SurgeryKey

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Embeddings of a subset -/

section Subset

variable {κ : ℝ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **`Φ : K → Y` embeds the subset `K` of the singular κ-spacetime `X` in the singular κ-spacetime `Y`**: it is a topological embedding, it matches the singular sets, and near every point `z ∈ K` which has a chart `e`, and for every chart `e'` at `Φ z`,
it is the restriction to `K` of one element of `G_κ`. `K` need not be open. -/
structure IsEmbeddingOn (A : SingularKStructure κ X) (K : Set X) (A' : SingularKStructure κ Y) (Φ : K → Y) : Prop where
  embedding : IsEmbedding Φ
  sing : ∀ z : K, Φ z ∈ A'.sing ↔ (z : X) ∈ A.sing
  reads : ∀ z : K, ∀ e ∈ A.atlas, (z : X) ∈ e.source → ∀ e' ∈ A'.atlas, Φ z ∈ e'.source → ∃ g : kGroup κ 2, ∀ᶠ y in 𝓝 z, e' (Φ y) = g • e y

variable {A : SingularKStructure κ X} {A' : SingularKStructure κ Y} {A'' : SingularKStructure κ Z} {K : Set X} {Φ : K → Y}

theorem notMem_sing_of_mem_source {e : OpenPartialHomeomorph X (kModel κ 2)} (he : e ∈ A.atlas) {x : X} (hx : x ∈ e.source) : x ∉ A.sing := by
  have : x ∈ support A.atlas := mem_support.2 ⟨e, he, hx⟩
  rwa [A.support_eq] at this

/-- An embedding of a subset followed by an isometric embedding of record. -/
theorem IsEmbeddingOn.comp (h : IsEmbeddingOn A K A' Φ) {j : Y → Z} (hj : A'.IsIsometricEmbedding A'' j) : IsEmbeddingOn A K A'' (j ∘ Φ) := by
  have hje : IsEmbedding j := hj.isOpenEmbedding.isEmbedding
  obtain ⟨ψ, hψ, rfl, h1, h2⟩ := hj
  have hs : ∀ y, y ∈ ψ.source := fun y => hψ ▸ mem_univ y
  refine ⟨hje.comp h.embedding, fun z => (h1 _ (hs _)).trans (h.sing z), fun z e he hze e'' he'' hze'' => ?_⟩
  have hreg : Φ z ∉ A'.sing := fun h3 => notMem_sing_of_mem_source he hze ((h.sing z).1 h3)
  obtain ⟨e', he', hze'⟩ := A'.exists_chart hreg
  obtain ⟨g, hg⟩ := h.reads z e he hze e' he' hze'
  obtain ⟨g', hg'⟩ := h2 _ (hs _) hreg e' he' hze' e'' he'' hze''
  refine ⟨g' * g, ?_⟩
  filter_upwards [hg, h.embedding.continuous.continuousAt.eventually hg'] with y h3 h4
  rw [mul_smul, ← h3]; exact h4

/-- **On an open part whose image is open an embedding of a subset is an isomorphism of record** between open sets. -/
theorem IsEmbeddingOn.exists_isIso (h : IsEmbeddingOn A K A' Φ) {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUK : U ⊆ K) (hVΦ : V ⊆ range Φ)
    (hUV : ∀ z : K, Φ z ∈ V ↔ (z : X) ∈ U) (hne : U.Nonempty) :
    ∃ Θ : OpenPartialHomeomorph X Y, Θ.source = U ∧ Θ.target = V ∧ (∀ z : K, (z : X) ∈ U → Θ z = Φ z) ∧ A.IsIso A' Θ := by
  haveI : Nonempty U := hne.to_subtype
  let i : U → K := inclusion hUK
  have hf : IsOpenEmbedding (Φ ∘ i) := ⟨h.embedding.comp (IsEmbedding.inclusion hUK), by
    have : range (Φ ∘ i) = V := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩; exact (hUV _).2 z.2
      · intro hy
        obtain ⟨z, rfl⟩ := hVΦ hy
        exact ⟨⟨z, (hUV z).1 hy⟩, rfl⟩
    rw [this]; exact hV⟩
  let Θ := (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)).symm.trans (hf.toOpenPartialHomeomorph (Φ ∘ i))
  have h1 : Θ.source = U := by simp [Θ]
  have h2 : Θ.target = V := by
    simp only [Θ, OpenPartialHomeomorph.trans_target, IsOpenEmbedding.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.symm_target, IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    ext y
    constructor
    · rintro ⟨z, rfl⟩; exact (hUV _).2 z.2
    · intro hy
      obtain ⟨z, rfl⟩ := hVΦ hy
      exact ⟨⟨z, (hUV z).1 hy⟩, rfl⟩
  have h3 : ∀ z : K, (z : X) ∈ U → Θ z = Φ z := fun z hz => by
    show Φ (i ((hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)).symm z)) = Φ z
    congr 1
    have : (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)).symm z = ⟨z, hz⟩ :=
      (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)).left_inv (x := ⟨z, hz⟩) (mem_univ _)
    rw [this]
  refine ⟨Θ, h1, h2, h3, fun x hx => ?_, fun x hx _ e he hxe e' he' hxe' => ?_⟩
  · rw [h1] at hx
    rw [h3 ⟨x, hUK hx⟩ hx]; exact h.sing _
  · rw [h1] at hx
    rw [h3 ⟨x, hUK hx⟩ hx] at hxe'
    obtain ⟨g, hg⟩ := h.reads ⟨x, hUK hx⟩ e he hxe e' he' hxe'
    refine ⟨g, ?_⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at hg
    filter_upwards [hg, hU.mem_nhds hx] with y h4 h5
    rw [h3 ⟨y, hUK h5⟩ h5]; exact h4 ⟨y, hUK h5⟩ rfl

end Subset

/-! ## 2. The suspension of a homeomorphism of two subsets, with a change of radius -/

section Partial

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}

omit [TopologicalSpace S] in
/-- `{p₀} ∪ e(C)` is the image of `susp(C)`. -/
theorem range_map_subtypeVal {C : Set S} (hC : C.Nonempty) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) : range (Susp.map ((↑) : C → S)) = insert x (suspCone C) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨q, rfl⟩ := Susp.mk_surjective w
    rcases eq_zero_or_pos q.2 with h | h
    · exact Or.inl (Susp.eq_of_mem_O (show Susp.mk ((q.1 : S), q.2) ∈ (Susp.O : Set (Susp S)) from h) hx)
    · exact Or.inr ⟨((q.1 : S), q.2), ⟨q.1.2, h⟩, rfl⟩
  · rintro (rfl | ⟨q, ⟨h1, h2⟩, rfl⟩)
    · obtain ⟨c, hc⟩ := hC
      exact ⟨Susp.mk (⟨c, hc⟩, 0), Susp.eq_of_mem_O (show Susp.mk (c, 0) ∈ (Susp.O : Set (Susp S)) from rfl) hx⟩
    · exact ⟨Susp.mk (⟨q.1, h1⟩, q.2), rfl⟩

/-- **The rescaled suspension of `φ : C ≃ₜ C'`**: `[σ, r] ↦ [φ σ, ρ(σ) r]` is a homeomorphism of `{p₀} ∪ e(C)` onto `{p₀'} ∪ e(C')`, the vertex to the vertex, if `ρ` is continuous between two positive constants. `C` need not be open. -/
theorem exists_partial_susp {C : Set S} {C' : Set S'} (hC : C.Nonempty) (hC' : C'.Nonempty) (φ : C ≃ₜ C') {ρ : C → ℝ≥0} (hρ : Continuous ρ) {m m' : ℝ≥0} (hm : 0 < m)
    (h1 : ∀ p, m ≤ ρ p) (h2 : ∀ p, ρ p ≤ m') {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {x' : Susp S'} (hx' : x' ∈ (Susp.O : Set (Susp S'))) :
    ∃ Φ : (insert x (suspCone C) : Set (Susp S)) ≃ₜ (insert x' (suspCone C') : Set (Susp S')), (Φ ⟨x, mem_insert _ _⟩ : Susp S') = x' ∧
      ∀ (q : C) (r : ℝ≥0) (z : (insert x (suspCone C) : Set (Susp S))), (z : Susp S) = Susp.mk ((q : S), r) → (Φ z : Susp S') = Susp.mk ((φ q : S'), ρ q * r) := by
  let j := (Susp.isEmbedding_map (IsEmbedding.subtypeVal (p := (· ∈ C)))).toHomeomorph.trans (Homeomorph.setCongr (range_map_subtypeVal hC hx))
  let j' := (Susp.isEmbedding_map (IsEmbedding.subtypeVal (p := (· ∈ C')))).toHomeomorph.trans (Homeomorph.setCongr (range_map_subtypeVal hC' hx'))
  let Φ := j.symm.trans (((Susp.scaleHomeo hρ hm h1 h2).trans (suspCongr φ)).trans j')
  have key : ∀ (q : C) (r : ℝ≥0) (z : (insert x (suspCone C) : Set (Susp S))), (z : Susp S) = Susp.mk ((q : S), r) → (Φ z : Susp S') = Susp.mk ((φ q : S'), ρ q * r) := fun q r z hz => by
    have e : z = j (Susp.mk (q, r)) := Subtype.ext hz
    rw [e]
    show (j' (((Susp.scaleHomeo hρ hm h1 h2).trans (suspCongr φ)) (j.symm (j _))) : Susp S') = _
    rw [j.symm_apply_apply]; rfl
  refine ⟨Φ, ?_, key⟩
  obtain ⟨c, hc⟩ := hC
  rw [key ⟨c, hc⟩ 0 _ (Susp.eq_of_mem_O hx rfl)]
  exact Susp.eq_of_mem_O (show ρ _ * 0 = 0 from mul_zero _) hx'

omit [TopologicalSpace S] in
/-- A point `[σ, r]`, `r > 0`, of `{p₀} ∪ e(C)` has `σ ∈ C`. -/
theorem mem_of_mk_mem {C : Set S} {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {q : S × ℝ≥0} (hq : 0 < q.2) (h : Susp.mk q ∈ insert x (suspCone C)) : q.1 ∈ C := by
  rcases h with h | ⟨q', ⟨h3, h4⟩, h5⟩
  · exact absurd (show q.2 = 0 from by have : Susp.mk q ∈ (Susp.O : Set (Susp S)) := h ▸ hx
                                       exact this) hq.ne'
  · rw [← Susp.eq_of_mk_eq_of_pos h5 h4]; exact h3

/-- **The rescaled suspension in the cone charts**: if `ρ(q) c(φ q) = G a(q)` on the lifts near every point of `C`, one `G ∈ SO₀(1,2)`, then near every point of `{p₀} ∪ e(C)` which has a cone chart the map is one element `diag(1, G)` of `G_κ`. -/
theorem partial_susp_reads (κ : ℝ) {C : Set S} {C' : Set S'} (φ : C ≃ₜ C') {ρ : C → ℝ≥0} {x : Susp S} {x' : Susp S'} (hx : x ∈ (Susp.O : Set (Susp S)))
    (hread : ∀ p : C, ∀ a ∈ B.atlas, (p : S) ∈ a.chart.source → ∀ c ∈ B'.atlas, (φ p : S') ∈ c.chart.source →
        ∃ G : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 p, ((ρ q : ℝ≥0) : ℝ) • c.lift (φ q) = (G : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift q))
    (Φ : (insert x (suspCone C) : Set (Susp S)) ≃ₜ (insert x' (suspCone C') : Set (Susp S')))
    (hΦ : ∀ (q : C) (r : ℝ≥0) (z : (insert x (suspCone C) : Set (Susp S))), (z : Susp S) = Susp.mk ((q : S), r) → (Φ z : Susp S') = Susp.mk ((φ q : S'), ρ q * r))
    (z : (insert x (suspCone C) : Set (Susp S))) (e) (he : e ∈ (B.kSuspStructure κ).atlas) (hze : (z : Susp S) ∈ e.source) (e') (he' : e' ∈ (B'.kSuspStructure κ).atlas) (hze' : (Φ z : Susp S') ∈ e'.source) :
    ∃ g : kGroup κ 2, ∀ᶠ y in 𝓝 z, e' (Φ y) = g • e y := by
  obtain ⟨a, ha', rfl⟩ := he
  obtain ⟨b', hb', rfl⟩ := he'
  rw [LiftedChart.kConeChart_source] at hze hze'
  obtain ⟨q, ⟨hq1, hq2⟩, hqz⟩ := hze
  have hqC : q.1 ∈ C := mem_of_mk_mem hx hq2 (hqz ▸ z.2)
  rw [hΦ ⟨q.1, hqC⟩ q.2 z hqz.symm] at hze'
  obtain ⟨q', ⟨hq'1, hq'2⟩, hqq'⟩ := hze'
  rw [Susp.eq_of_mk_eq_of_pos hqq' hq'2] at hq'1
  obtain ⟨g, hg⟩ := hread ⟨q.1, hqC⟩ a ha' hq1 b' hb' hq'1
  refine ⟨kLinGroup κ 2 g, ?_⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at hg
  rw [nhds_subtype_eq_comap, eventually_comap, ← hqz, Susp.nhds_mk_of_pos hq2, eventually_map]
  filter_upwards [(continuous_fst.tendsto q).eventually hg, (isOpen_lt continuous_const continuous_snd).mem_nhds hq2] with Q hQ hQ2 y hy
  have hQC : Q.1 ∈ C := mem_of_mk_mem hx hQ2 (hy ▸ y.2)
  apply Subtype.ext
  rw [hΦ ⟨Q.1, hQC⟩ Q.2 y hy, hy]
  show kStraight κ (((ρ ⟨Q.1, hQC⟩ * Q.2 : ℝ≥0) : ℝ) • b'.lift (φ ⟨Q.1, hQC⟩)) = kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ ((Q.2 : ℝ) • a.lift Q.1))
  rw [NNReal.coe_mul, mul_comm, ← smul_smul, hQ ⟨Q.1, hQC⟩ rfl, ← map_smul, kStraight_lorentz κ g.2]

theorem notMem_sing_of_mem_suspCone (κ : ℝ) {K : Set S} (hK : K ∩ B.toSingular.sing = ∅) : ∀ z ∈ suspCone K, z ∉ (B.kSuspStructure κ).sing := by
  rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩ h3
  have h4 := (B.mk_mem_kSuspSing_iff h2).1 h3
  exact (hK ▸ (⟨h1, h4⟩ : q.1 ∈ K ∩ B.toSingular.sing) : q.1 ∈ (∅ : Set S))

theorem isOpen_suspCone {U : Set S} (hU : IsOpen U) : IsOpen (suspCone U) := Susp.isOpen_image_mk (hU.prod isOpen_Ioi) fun _ hq => hq.2

end Partial

/-! ## 3. The complement of the future and the past of the vertex, in `e(𝔢(L_θ))` -/

section Link

variable {S : Type*} [TopologicalSpace S]

/-- **`e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))`** (l.2955), at `κ = −1`, for the curves of record of `e(Σ)` itself through its vertex (DEC-331 (a)). -/
def offFutures (B : LiftedSingularHSStructure S) (x : Susp S) : Set (Susp S) := (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x)ᶜ

/-- On a causally regular sphere of the lemma, `T` is the whole de Sitter part, and with the photons it is `closure T`. -/
theorem parts_of_picture {A : SingularHSStructure S} {T Hm Hp Cm Cp : Set S} (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) :
    A.dsPart = T ∧ A.dsPart ∪ A.photonPart = closure T := by
  have h1 : A.dsPart = T := by
    have h := hP.ds
    apply Subset.antisymm
    · intro p hp
      have : connectedComponentIn A.dsPart p ∈ A.dsRegions := ⟨p, hp, rfl⟩
      rw [h] at this
      rw [← show connectedComponentIn A.dsPart p = T from this]
      exact mem_connectedComponentIn hp
    · have : T ∈ A.dsRegions := by rw [h]; rfl
      obtain ⟨p, -, rfl⟩ := this
      exact connectedComponentIn_subset _ _
  refine ⟨h1, ?_⟩
  rw [h1, hP.photons, ← union_assoc]; exact (hA.annulus hP).2.2.2

/-- **What the complement is** (l.2961–2963): `{p₀} ∪ suspCone (closure D)`, `D = T` the de Sitter part. The printed `e(D)`, which contains `p₀` (l.630–636), is `{p₀} ∪ suspCone D`: the light cone is not in it. -/
theorem offFutures_eq {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) {T Hm Hp Cm Cp : Set S} (hP : Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp)
    {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) : offFutures B x = insert x (suspCone (closure T)) := by
  rw [offFutures, B.compl_ownChron_vertex hB hx, (parts_of_picture hA hP).2]

/-- **The embedding in `e(Σ_θ)`**, `Σ_θ = 𝔢(L)` the link of a point of the line of `𝒫_θ` (l.2964–2967), for one lifted structure of `Σ`. -/
theorem exists_embedding_susp {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) {T Hm Hp Cm Cp : Set S}
    (hP : Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp) {f : GTilde} {θ : ℝ} (hf : HasHolonomy B.toSingular Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ)
    {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = θ)
    {x' : Susp (BiSusp L)} (hx' : x' ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    ∃ Φ : offFutures B x → Susp (BiSusp L), IsEmbeddingOn (B.kSuspStructure (-1)) (offFutures B x) (Δ.liftedSusp.kSuspStructure (-1)) Φ ∧ (∀ z : offFutures B x, (z : Susp S) = x → Φ z = x') ∧
      range Φ = offFutures Δ.liftedSusp x' ∧ ∀ z : offFutures B x, Φ z ∈ suspCone Δ.liftedSusp.toSingular.dsPart ↔ (z : Susp S) ∈ suspCone B.toSingular.dsPart := by
  have hB' := Δ.isLiftedSingularHSSurface
  have hA' : IsRegularSphere Δ.liftedSusp.toSingular := by rw [Δ.toSingular_liftedSusp]; exact isRegularSphere_susp Δ hp
  obtain ⟨-, hs, -, h⟩ := iso_suspension hA hP hf he hθ
  obtain ⟨T', Hm', Hp', Cm', Cp', φ, hP', hs', hφ⟩ := h L C Δ hp hC
  rw [← Δ.toSingular_liftedSusp] at hP' hs' hφ
  have H := (hA.annulus hP).1
  have H' := (hA'.annulus hP').1
  haveI := H.compact
  have hTne : T.Nonempty := by obtain ⟨p, hp, rfl⟩ := H.region; exact ⟨p, mem_connectedComponentIn hp⟩
  have hTne' : T'.Nonempty := by obtain ⟨p, hp, rfl⟩ := H'.region; exact ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨ρ, m, m', hρ, hm, hb, hr⟩ := hφ.exists_radius rfl rfl (hA.surface.isOpen_of_mem_dsRegions H.region) isClosed_closure.isCompact hs hs'
  obtain ⟨Φ, k1, k2⟩ := exists_partial_susp hTne.closure hTne'.closure φ hρ hm (fun p => (hb p).1) (fun p => (hb p).2) hx hx'
  have k3 := partial_susp_reads (-1) (B := B) (B' := Δ.liftedSusp) φ (x' := x') hx hr Φ k2
  rw [offFutures_eq hB hA hP hx, offFutures_eq hB' hA' hP' hx', (parts_of_picture hA hP).1, (parts_of_picture hA' hP').1]
  have hx1 : ∀ z : (insert x (suspCone (closure T)) : Set (Susp S)), (z : Susp S) = x → (Φ z : Susp (BiSusp L)) = x' := fun z hz => by
    obtain rfl : z = ⟨x, mem_insert _ _⟩ := Subtype.ext hz
    exact k1
  have hx2 : ∀ z : (insert x (suspCone (closure T)) : Set (Susp S)), (z : Susp S) ≠ x → (z : Susp S) ∈ suspCone (closure T) ∧ (Φ z : Susp (BiSusp L)) ∈ suspCone (closure T') := fun z hz =>
    ⟨z.2.resolve_left hz, (Φ z).2.resolve_left fun h => hz (congrArg Subtype.val (Φ.injective (Subtype.ext (h.trans k1.symm) : Φ z = Φ ⟨x, mem_insert _ _⟩)))⟩
  refine ⟨fun z => Φ z, ⟨IsEmbedding.subtypeVal.comp Φ.isEmbedding, fun z => ?_, k3⟩, hx1, ?_, fun z => ?_⟩
  · by_cases hz : (z : Susp S) = x
    · exact iff_of_true (Or.inl ((hx1 z hz).symm ▸ hx')) (Or.inl (hz.symm ▸ hx))
    · exact iff_of_false (notMem_sing_of_mem_suspCone _ hs' _ (hx2 z hz).2) (notMem_sing_of_mem_suspCone _ hs _ (hx2 z hz).1)
  · have : (fun z => (Φ z : Susp (BiSusp L))) = Subtype.val ∘ Φ := rfl
    rw [this, range_comp, Φ.range_coe, image_univ, Subtype.range_coe]
  · show (Φ z : Susp (BiSusp L)) ∈ _ ↔ _
    by_cases hz : (z : Susp S) = x
    · rw [hx1 z hz, hz, LiftedSingularHSStructure.mem_suspCone_iff, LiftedSingularHSStructure.mem_suspCone_iff, show x.r = 0 from hx, show x'.r = 0 from hx']
      simp
    · obtain ⟨q, ⟨h1, h2⟩, h3⟩ := (hx2 z hz).1
      have h4 := k2 ⟨q.1, h1⟩ q.2 z h3.symm
      have h5 : 0 < ρ ⟨q.1, h1⟩ * q.2 := mul_pos (hm.trans_le (hb _).1) h2
      rw [h4, ← h3, LiftedSingularHSStructure.mem_suspCone_iff, LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos h5, Susp.dir_mk_of_pos h2]
      exact ⟨fun h => ⟨h2, (hφ.region _).1 h.2⟩, fun h => ⟨h5, (hφ.region _).2 h.2⟩⟩

end Link

/-! ## 4. The model `𝒫_θ` of a massive particle of cone angle `θ` -/

section Particle

open AdSCover SphHemiCone

/-- **The space `𝒫_θ`** (l.1142–1156, l.2827): `ℝ × H_θ`, a point `(t, [σ, φ])` of time `t`, at the distance `σ ∈ [0, π/2[` of the line in the conformal static metric, of direction `φ ∈ ℝ/θℤ`. The line `c` is `σ = 0`. -/
abbrev ParticleSpace (θ : ℝ) : Type := ℝ × SphHemiCone θ

variable {θ : ℝ} [hθ : Fact (0 < θ)]

/-- The half-width of the sectors of the charts. -/
def width (θ : ℝ) : ℝ := min (θ / 4) (2 * Real.pi / 4)

omit hθ in
theorem width_le_left : width θ ≤ θ / 4 := min_le_left _ _
omit hθ in
theorem width_le_right : width θ ≤ 2 * Real.pi / 4 := min_le_right _ _
theorem width_pos : 0 < width θ := lt_min (by linarith [hθ.out]) (by positivity)

/-- The real representative of the direction of `x` near `φ₀`. -/
def secAngle (φ₀ : ℝ) (x : SphHemiCone θ) : ℝ := φ₀ + angRep θ (SphHemiCone.dirOf x - φ₀)

theorem coe_secAngle (φ₀ : ℝ) (x : SphHemiCone θ) : ((secAngle φ₀ x : ℝ) : AddCircle θ) = SphHemiCone.dirOf x := by
  rw [secAngle, AddCircle.coe_add, coe_angRep]; abel

theorem continuousAt_secAngle {φ₀ : ℝ} {x : SphHemiCone θ} (hx : x ∈ sector θ φ₀ (width θ)) : ContinuousAt (secAngle φ₀) x := by
  have h : ‖SphHemiCone.dirOf x - (φ₀ : AddCircle θ)‖ < θ / 2 := by linarith [hx.2, width_le_left (θ := θ), hθ.out]
  have hb : ContinuousAt (fun y : SphHemiCone θ => SphHemiCone.dirOf y - (φ₀ : AddCircle θ)) x := (continuousAt_dirOf hx.1).sub continuousAt_const
  exact continuousAt_const.add (ContinuousAt.comp_of_eq (g := angRep θ) (f := fun y : SphHemiCone θ => SphHemiCone.dirOf y - (φ₀ : AddCircle θ)) (continuousAt_angRep h) hb rfl)

/-- **The point of `ũAdS₃` of static polar coordinates `(t, σ, φ)`**, `φ ∈ ℝ`: time `t`, space coordinate `tan σ e^{iφ}`. The line `c` is `σ = 0`; `φ` constant is a time-like half-plane bounded by `c`. -/
def adsPolar (t σ φ : ℝ) : AdSCover 2 := AdSCover.mk t (polarVec σ φ)

/-- **The chart of `𝒫_θ` about the direction `φ₀`**, into `ũAdS₃`: a sector of the wedge is put back in place. -/
def particleChart (θ φ₀ : ℝ) [Fact (0 < θ)] : OpenPartialHomeomorph (ParticleSpace θ) (AdSCover 2) :=
  ((OpenPartialHomeomorph.refl ℝ).prod (sectorPH θ (2 * Real.pi) φ₀ (width θ) width_le_left width_le_right)).trans
    (((OpenPartialHomeomorph.refl ℝ).prod sphHemiConeTwoPiIso.toHomeomorph.toOpenPartialHomeomorph).trans adsStaticHomeo.symm.toOpenPartialHomeomorph)

theorem mem_particleChart_source {φ₀ : ℝ} {z : ParticleSpace θ} : z ∈ (particleChart θ φ₀).source ↔ z.2 ∈ sector θ φ₀ (width θ) := by
  simp [particleChart, sectorPH]

theorem particleChart_apply (φ₀ : ℝ) (z : ParticleSpace θ) : particleChart θ φ₀ z = adsPolar z.1 (rad z.2) (secAngle φ₀ z.2) := by
  show adsStaticHomeo.symm ((z.1, sphHemiConeTwoPiIso (sectorMap θ (2 * Real.pi) φ₀ z.2))) = _
  rw [adsStaticHomeo_symm_apply]
  show AdSCover.mk _ _ = AdSCover.mk _ _
  congr 1
  show Complex.orthonormalBasisOneI.repr (GX.Cone.toPlane _) = _
  rw [polarVec, GX.Cone.toPlane]
  congr 2
  show ((AddCircle.toCircle ((secAngle φ₀ z.2 : ℝ) : AddCircle (2 * Real.pi)) : ℂ)) = _
  rw [AddCircle.toCircle_apply_mk, div_self (by positivity), one_mul]

/-- The rotation of angle `a` about the line `c`, « the elliptic isometry of `ũAdS₃` fixing `c` pointwise » (l.1149–1150), read in `G₋₁`. -/
def lineRot (a : ℝ) : kGroup (-1) 2 := ⟨kLin (minkSpaceRot (Circle.exp a)), kLin_mem_kGroup _ (minkSpaceRot_mem_lorentz _)⟩

theorem spaceRot_polarVec (a σ φ : ℝ) : spaceRot (Circle.exp a) (polarVec σ φ) = polarVec σ (φ + a) := by
  simp only [spaceRot, polarVec, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, rotation_apply, Circle.exp_add, Circle.coe_mul]
  congr 1; ring

theorem lineRot_smul_adsPolar (a t σ φ : ℝ) : lineRot a • adsCover (adsPolar t σ φ) = adsCover (adsPolar t σ (φ + a)) := by
  apply Subtype.ext
  show kLin (minkSpaceRot (Circle.exp a)) (adsCoverMap (adsPolar t σ φ)) = adsCoverMap (adsPolar t σ (φ + a))
  have h : adsRad (polarVec σ (φ + a)) = adsRad (polarVec σ φ) := by rw [← spaceRot_polarVec, adsRad, adsRad, LinearIsometryEquiv.norm_map]
  simp only [kLin_apply, minkSpaceRot_apply, adsCoverMap, adsPolar, angle_mk, space_mk, spaceRot_polarVec, h]

/-- Two real functions, continuous at a point, which agree modulo `p` near it differ by a constant near it. -/
theorem eventually_eq_add_of_coe_eq {Q : Type*} [TopologicalSpace Q] {p : ℝ} (hp : 0 < p) {f g : Q → ℝ} {q : Q} (hf : ContinuousAt f q) (hg : ContinuousAt g q)
    (h : ∀ᶠ z in 𝓝 q, ((f z : ℝ) : AddCircle p) = g z) : ∃ a : ℝ, ∀ᶠ z in 𝓝 q, f z = g z + a := by
  refine ⟨f q - g q, ?_⟩
  filter_upwards [h, (hf.sub hg) (Metric.ball_mem_nhds _ hp)] with z h1 h2
  have h3 := h.self_of_nhds
  rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at h2
  change |f z - g z - (f q - g q)| < p at h2
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1 h3
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h3
  rw [← hn, ← hm, zsmul_eq_mul, zsmul_eq_mul, ← sub_mul, abs_mul, abs_of_pos hp] at h2
  have h4 : |((n - m : ℤ) : ℝ)| < 1 := by
    rw [Int.cast_sub]; by_contra hc; rw [not_lt] at hc; nlinarith
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h4
  rw [← hm, ← h4, hn]; ring

/-- **The reading of `𝒫_θ` through real directions.** Let `q ↦ F q ∈ 𝒫_θ` have a real direction `ψ q`, both continuous at `q₀`. Then every chart `(particleChart θ φ₀).trans e`, `e` a chart of `ũAdS₃`, reads `F q` near `q₀` as one element of `G₋₁` applied to the point of `ũAdS₃` of polar coordinates `(t, σ, ψ q)`. -/
theorem exists_chart_reading {Q : Type*} [TopologicalSpace Q] {F : Q → ParticleSpace θ} {ψ : Q → ℝ} {q₀ : Q} (hF : ContinuousAt F q₀) (hψ : ContinuousAt ψ q₀)
    (hd : ∀ᶠ q in 𝓝 q₀, SphHemiCone.dirOf (F q).2 = (ψ q : AddCircle θ)) {φ₀ : ℝ} {e : OpenPartialHomeomorph (AdSCover 2) (kModel (-1) 2)} (he : e ∈ adsCoverStructure.atlas)
    (h : F q₀ ∈ ((particleChart θ φ₀).trans e).source) :
    ∃ g : kGroup (-1) 2, ∀ᶠ q in 𝓝 q₀, ((particleChart θ φ₀).trans e) (F q) = g • adsCover (adsPolar (F q).1 (rad (F q).2) (ψ q)) := by
  rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at h
  have hs := mem_particleChart_source.1 h.1
  have hsec : ContinuousAt (fun q => secAngle φ₀ (F q).2) q₀ := ContinuousAt.comp_of_eq (g := secAngle φ₀) (f := fun q => (F q).2) (continuousAt_secAngle hs) (continuous_snd.continuousAt.comp hF) rfl
  obtain ⟨a, ha⟩ := eventually_eq_add_of_coe_eq hθ.out hsec hψ (hd.mono fun q hq => (coe_secAngle φ₀ _).trans hq)
  have he' : e ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by rw [← maximalAtlas_adsCover]; exact he
  obtain ⟨g, hg⟩ := he' _ h.2
  have hc : ContinuousAt (fun q => particleChart θ φ₀ (F q)) q₀ := ContinuousAt.comp_of_eq ((particleChart θ φ₀).continuousAt h.1) hF rfl
  refine ⟨g⁻¹ * lineRot a, ?_⟩
  filter_upwards [ha, hc.eventually hg] with q h1 h2
  rw [mul_smul, lineRot_smul_adsPolar, ← h1, ← particleChart_apply, eq_inv_smul_iff]
  simpa only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq, OpenPartialHomeomorph.coe_trans, Function.comp_apply] using h2.symm

/-- **The singular AdS spacetime `𝒫_θ`**, « the singular model space » (l.2827), the massive particle of cone angle `θ` (l.1142–1159), every `θ > 0`: the space `ℝ × H_θ`, singular along `c = ℝ × {apex}`, with the charts of its sectors into `ũAdS₃`. That it is the wedge of angle `θ` with its two faces glued by the rotation about `c` is `isQuotientMap_wedge`, `wedge_eq_iff`, `wedge_reads`. -/
def particleStructure (θ : ℝ) [Fact (0 < θ)] : SingularKStructure (-1) (ParticleSpace θ) where
  sing := univ ×ˢ {apex}
  atlas := {c | ∃ φ₀ : ℝ, ∃ e ∈ adsCoverStructure.atlas, c = (particleChart θ φ₀).trans e}
  compatible := by
    rintro _ ⟨φ₀, e, he, rfl⟩ _ ⟨φ₁, e', he', rfl⟩
    refine symm_trans_mem_gxGroupoid fun z hz => ?_
    have h1 : z.2 ∈ sector θ φ₀ (width θ) := mem_particleChart_source.1 (((particleChart θ φ₀).trans_source e ▸ hz.1).1)
    have hc : ContinuousAt (fun w : ParticleSpace θ => secAngle φ₀ w.2) z := ContinuousAt.comp_of_eq (g := secAngle φ₀) (f := Prod.snd) (continuousAt_secAngle h1) continuous_snd.continuousAt rfl
    have hd : ∀ᶠ w : ParticleSpace θ in 𝓝 z, SphHemiCone.dirOf w.2 = ((secAngle φ₀ w.2 : ℝ) : AddCircle θ) := Eventually.of_forall fun w => (coe_secAngle φ₀ w.2).symm
    obtain ⟨g, hg⟩ := exists_chart_reading (F := id) continuousAt_id hc hd he hz.1
    obtain ⟨g', hg'⟩ := exists_chart_reading (F := id) continuousAt_id hc hd he' hz.2
    refine ⟨g' * g⁻¹, ?_⟩
    filter_upwards [hg, hg'] with w h2 h3
    have h2 : (((particleChart θ φ₀).trans e) w) = _ := h2
    rw [h2, mul_smul, inv_smul_smul]; exact h3
  support_eq := by
    ext z
    rw [mem_support]
    constructor
    · rintro ⟨_, ⟨φ₀, e, -, rfl⟩, hz⟩ ⟨-, hz'⟩
      have h1 := (mem_particleChart_source.1 (((particleChart θ φ₀).trans_source e ▸ hz).1)).1
      rw [rad_eq_zero.2 hz'] at h1
      exact lt_irrefl _ h1
    · intro hz
      have hr : 0 < rad z.2 := lt_of_le_of_ne (rad_nonneg _) fun h => hz ⟨trivial, rad_eq_zero.1 h.symm⟩
      obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (SphHemiCone.dirOf z.2)
      have h1 : z ∈ (particleChart θ φ).source := mem_particleChart_source.2 ⟨hr, by
        rw [← hφ]; show ‖((φ : ℝ) : AddCircle θ) - _‖ < _
        rw [sub_self, norm_zero]; exact width_pos⟩
      obtain ⟨e, he, hze⟩ := adsCoverStructure.exists_chart (x := particleChart θ φ z) (by simp)
      exact ⟨_, ⟨φ, e, he, rfl⟩, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨h1, hze⟩⟩

theorem mem_particle_sing_iff {z : ParticleSpace θ} : z ∈ (particleStructure θ).sing ↔ rad z.2 = 0 := by
  rw [rad_eq_zero]; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-! ### `𝒫_θ` is the wedge with its faces glued -/

/-- The coordinates `((t, φ), σ)`, `0 ≤ φ ≤ θ`, `0 ≤ σ < π/2`, of the closed wedge `D` of angle `θ` about `c`, « wrapping around `c`, maybe several times » if `θ > 2π` (l.1142–1148, l.1157–1158). The faces are `φ = 0` and `φ = θ`. -/
abbrev Wedge (θ : ℝ) : Type := (ℝ × Icc (0 : ℝ) θ) × Ico (0 : ℝ) (Real.pi / 2)

/-- The gluing map of the wedge. -/
def wedge (q : Wedge θ) : ParticleSpace θ := (q.1.1, SphHemiCone.mk ⟨q.2, ((q.1.2 : ℝ) : AddCircle θ), q.2.2.1, q.2.2.2⟩)

omit hθ in
theorem continuous_wedge : Continuous (wedge (θ := θ)) := by
  have h0 : ∀ u : ℝ, 0 ≤ Real.arctan |u| := fun u => Real.arctan_nonneg.2 (abs_nonneg _)
  have h := SphHemiCone.continuous_mk_polar (α := θ) (f := fun u => Real.arctan |u|) (by fun_prop) h0 fun u => Real.arctan_lt_pi_div_two _
  have ht : Continuous fun q : Wedge θ => Real.tan (q.2 : ℝ) := by
    refine continuous_iff_continuousAt.2 fun q => ContinuousAt.comp_of_eq (g := Real.tan) (f := fun q : Wedge θ => (q.2 : ℝ)) (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [q.2.2.1, Real.pi_pos], q.2.2.2⟩).ne') (continuous_subtype_val.comp continuous_snd).continuousAt rfl
  have h2 := h.comp (f := fun q : Wedge θ => (Real.tan (q.2 : ℝ), ((q.1.2 : ℝ) : AddCircle θ))) (ht.prodMk ((AddCircle.continuous_mk' θ).comp (continuous_subtype_val.comp continuous_fst.snd)))
  refine continuous_fst.fst.prodMk (h2.congr fun q => ?_)
  show SphHemiCone.mk _ = SphHemiCone.mk _
  congr 1
  refine SphHemiConePoint.ext ?_ rfl
  show Real.arctan |Real.tan (q.2 : ℝ)| = q.2
  rw [abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two q.2.2.1 q.2.2.2.le), Real.arctan_tan (by linarith [q.2.2.1, Real.pi_pos]) q.2.2.2]

omit hθ in
theorem mk_eq_mk_iff_dir {p q : SphHemiConePoint θ} : SphHemiCone.mk p = SphHemiCone.mk q ↔ p.σ = q.σ ∧ (p.σ = 0 ∨ p.θ = q.θ) := by
  constructor
  · intro h
    have h1 : p.σ = q.σ := by rw [← rad_mk p, h, rad_mk]
    refine ⟨h1, or_iff_not_imp_left.2 fun h0 => ?_⟩
    have hp : 0 < p.σ := lt_of_le_of_ne p.σ_nonneg (Ne.symm h0)
    rw [← dirOf_mk hp, h, dirOf_mk (h1 ▸ hp)]
  · rintro ⟨h1, h2 | h2⟩
    · exact mk_eq_mk_of_σ_eq_zero h2 (h1 ▸ h2)
    · rw [SphHemiConePoint.ext h1 h2]

/-- **The identifications of the gluing**: besides the coordinates of one point of the line `c`, only the two faces, `(t, 0, σ) ~ (t, θ, σ)`. -/
theorem wedge_eq_iff (q q' : Wedge θ) : wedge q = wedge q' ↔ q.1.1 = q'.1.1 ∧ (q.2 : ℝ) = q'.2 ∧
    ((q.2 : ℝ) = 0 ∨ (q.1.2 : ℝ) = q'.1.2 ∨ ((q.1.2 : ℝ) = 0 ∧ (q'.1.2 : ℝ) = θ) ∨ ((q.1.2 : ℝ) = θ ∧ (q'.1.2 : ℝ) = 0)) := by
  rw [wedge, wedge, Prod.ext_iff, mk_eq_mk_iff_dir]
  refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl ?_))
  have h0 := hθ.out
  obtain ⟨a1, a2⟩ := q.1.2.2
  obtain ⟨b1, b2⟩ := q'.1.2.2
  show ((q.1.2 : ℝ) : AddCircle θ) = ((q'.1.2 : ℝ) : AddCircle θ) ↔ _
  constructor
  · intro h
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    rw [zsmul_eq_mul] at hn
    have e1 : (-1 : ℝ) ≤ n := by by_contra h; rw [not_le] at h; nlinarith
    have e2 : (n : ℝ) ≤ 1 := by by_contra h; rw [not_le] at h; nlinarith
    have e1 : (-1 : ℤ) ≤ n := by exact_mod_cast e1
    have e2 : n ≤ (1 : ℤ) := by exact_mod_cast e2
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · push_cast at hn; exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · push_cast at hn; exact Or.inl (by linarith)
    · push_cast at hn; exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h]
    · rw [h1, h2, AddCircle.coe_period]; rfl
    · rw [h1, h2, AddCircle.coe_period]; rfl

/-- **`𝒫_θ` is the quotient of the wedge by the gluing of its faces.** -/
theorem isQuotientMap_wedge : IsQuotientMap (wedge (θ := θ)) := by
  have hr : Continuous fun z : ParticleSpace θ => ((z.1, ⟨rad z.2, rad_nonneg _, rad_lt _⟩) : ℝ × Ico (0 : ℝ) (Real.pi / 2)) :=
    continuous_fst.prodMk ((continuous_rad.comp continuous_snd).subtype_mk _)
  have hp : IsProperMap (wedge (θ := θ)) := by
    refine isProperMap_of_comp_of_t2 continuous_wedge hr ?_
    have h1 : IsProperMap fun q : (ℝ × Ico (0 : ℝ) (Real.pi / 2)) × Icc (0 : ℝ) θ => q.1 := isProperMap_fst_of_compactSpace
    let k : Wedge θ ≃ₜ (ℝ × Ico (0 : ℝ) (Real.pi / 2)) × Icc (0 : ℝ) θ :=
      { toFun := fun q => ((q.1.1, q.2), q.1.2), invFun := fun q => ((q.1.1, q.2), q.1.2), left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h2 := h1.comp k.isProperMap
    convert h2 using 1
    funext q
    exact Prod.ext rfl (Subtype.ext (rad_mk _))
  refine hp.isClosedMap.isQuotientMap continuous_wedge ?_
  rintro ⟨t, x⟩
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨φ, hφ, h⟩ : p.θ ∈ ((↑) : ℝ → AddCircle θ) '' Icc 0 (0 + θ) := by rw [AddCircle.coe_image_Icc_eq]; trivial
  refine ⟨((t, ⟨φ, by rwa [zero_add] at hφ⟩), ⟨p.σ, p.σ_nonneg, p.σ_lt⟩), Prod.ext rfl ?_⟩
  show SphHemiCone.mk _ = SphHemiCone.mk _
  exact mk_eq_mk_iff_dir.2 ⟨rfl, Or.inr h⟩

/-- **The structure of `𝒫_θ` is the one of the wedge**, `σ > 0`, the faces included: every chart of `𝒫_θ` reads the gluing map as one element of `G₋₁` applied to the point of `ũAdS₃` of polar coordinates `(t, σ, φ)`. -/
theorem wedge_reads {q : Wedge θ} {e : OpenPartialHomeomorph (ParticleSpace θ) (kModel (-1) 2)} (he : e ∈ (particleStructure θ).atlas) (h : wedge q ∈ e.source) :
    ∃ g : kGroup (-1) 2, ∀ᶠ q' in 𝓝 q, e (wedge q') = g • adsCover (adsPolar q'.1.1 q'.2 q'.1.2) := by
  obtain ⟨φ₀, e', he', rfl⟩ := he
  have h1 := (mem_particleChart_source.1 (((particleChart θ φ₀).trans_source e' ▸ h).1)).1
  have h2 : ∀ q' : Wedge θ, rad (wedge q').2 = q'.2 := fun q' => rad_mk _
  rw [h2] at h1
  obtain ⟨g, hg⟩ := exists_chart_reading (F := wedge) (ψ := fun q' : Wedge θ => (q'.1.2 : ℝ)) (q₀ := q) continuous_wedge.continuousAt (by fun_prop)
    (((continuous_subtype_val.comp continuous_snd).continuousAt.eventually (lt_mem_nhds h1)).mono fun q' h3 => dirOf_mk h3) he' h
  refine ⟨g, hg.mono fun q' h3 => ?_⟩
  rw [h3, h2]; rfl

end Particle

/-! ## 5. `e(Σ_θ)` is an open part of `𝒫_θ` -/

section Comparison

open AdSCover SphHemiCone

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `y ∈ ℝ²` is `|y| e^{iφ}` as soon as a complex number of coordinates `y` is. -/
theorem polarVec_arctan {y : EuclideanSpace ℝ (Fin 2)} {φ : ℝ} (h : (⟨y 0, y 1⟩ : ℂ) = (‖y‖ : ℂ) * (Circle.exp φ : ℂ)) : polarVec (Real.arctan ‖y‖) φ = y := by
  rw [polarVec, Real.tan_arctan, ← h]
  ext i; fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply]

theorem norm_eq_norm_mk (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ = ‖(⟨y 0, y 1⟩ : ℂ)‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_mk, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 1; ring

section Frame

variable (Δ : C.DevData) (F : TFrame C.pt)

/-- The vector of `[[E s, τ], r]` in the frame `F`, in which `p` is vertical. -/
def frameVec (q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) : 𝕄 := F.co (Δ.suspDev q)

theorem frameVec_fst (q) : (frameVec Δ F q).1 = F.ta (Δ.suspDev q) := rfl

theorem norm_frameVec_snd (q) : ‖(frameVec Δ F q).2‖ = ‖F.cz (Δ.suspDev q)‖ := norm_eq_norm_mk _

theorem ta_suspDev (q) : F.ta (Δ.suspDev q) = (q.2 : ℝ) * (Real.cos q.1.2 * F.κ + Real.sin q.1.2 * F.ta (Δ.vlift q.1.1)) := by
  rw [GammaLinkCircle.DevData.suspDev, F.ta_smul, ta_arcVec]

theorem cz_suspDev (q) : F.cz (Δ.suspDev q) = (((q.2 : ℝ) * Real.sin q.1.2 : ℝ) : ℂ) * F.cz (Δ.vlift q.1.1) := by
  rw [GammaLinkCircle.DevData.suspDev, F.cz_smul, cz_arcVec]; push_cast; ring

theorem norm_cz_suspDev (q) : ‖F.cz (Δ.suspDev q)‖ = (q.2 : ℝ) * Real.sin q.1.2 * ‖F.cz (Δ.vlift q.1.1)‖ := by
  rw [cz_suspDev, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (GammaLinkCircle.DevData.suspDev_nonneg q)]

/-- The angle and the distance of the point of `ũAdS₃` over a vector depend on its time coordinate and on the norm of its space coordinate only. -/
theorem adsConeLift_congr {u u' : 𝕄} (h1 : u.1 = u'.1) (h2 : ‖u.2‖ = ‖u'.2‖) :
    (adsConeLift 1 u).angle = (adsConeLift 1 u').angle ∧ ‖(adsConeLift 1 u).space‖ = ‖(adsConeLift 1 u').space‖ := by
  have hQ : Causal.Flat.minkQ u = Causal.Flat.minkQ u' := by simp only [Causal.Flat.minkQ, h1, h2]
  constructor
  · show Real.arccos 1 + Complex.arg ⟨kStrX (-1 * Causal.Flat.minkQ u), kStrM (-1 * Causal.Flat.minkQ u) * u.1⟩ = Real.arccos 1 + Complex.arg ⟨kStrX (-1 * Causal.Flat.minkQ u'), kStrM (-1 * Causal.Flat.minkQ u') * u'.1⟩
    rw [hQ, h1]
  · show ‖(1 : ℝ) • kStrM (-1 * Causal.Flat.minkQ u) • u.2‖ = ‖(1 : ℝ) • kStrM (-1 * Causal.Flat.minkQ u') • u'.2‖
    rw [one_smul, one_smul, norm_smul, norm_smul, hQ, h2]

theorem adsConeLift_space (u : 𝕄) : (adsConeLift 1 u).space = kStrM (-1 * Causal.Flat.minkQ u) • u.2 := by
  show (1 : ℝ) • _ = _
  rw [one_smul]; rfl

/-- The static distance of the point `[[E s, τ], r]`. -/
def rayDist (q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) : ℝ := Real.arctan ‖(adsConeLift 1 (frameVec Δ F q)).space‖

theorem rayDist_nonneg (q) : 0 ≤ rayDist Δ F q := Real.arctan_nonneg.2 (norm_nonneg _)
theorem rayDist_lt (q) : rayDist Δ F q < Real.pi / 2 := Real.arctan_lt_pi_div_two _

theorem rayDist_eq_zero_iff (q) : rayDist Δ F q = 0 ↔ (q.2 : ℝ) * Real.sin q.1.2 = 0 := by
  rw [rayDist, Real.arctan_eq_zero_iff, adsConeLift_space, norm_smul, mul_eq_zero, or_iff_right (norm_ne_zero_iff.2 (kStrM_pos _).ne'), norm_frameVec_snd, norm_cz_suspDev, mul_eq_zero,
    or_iff_left (norm_ne_zero_iff.2 (Δ.cz_vlift_ne F _))]

variable {Φ : ℝ → ℝ} (hΦ : ∀ s, (Circle.exp (Φ s) : ℂ) = F.cz (Δ.vlift s) / ‖F.cz (Δ.vlift s)‖)

include hΦ in
/-- **The point of `ũAdS₃` over `[[E s, τ], r]`** has the direction `Φ s`, the angle of the developing data. -/
theorem adsConeLift_frameVec (q) : adsConeLift 1 (frameVec Δ F q) = adsPolar (adsConeLift 1 (frameVec Δ F q)).angle (rayDist Δ F q) (Φ q.1.1) := by
  have h0 : (‖F.cz (Δ.vlift q.1.1)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (Δ.cz_vlift_ne F _)
  have h1 : F.cz (Δ.suspDev q) = (‖F.cz (Δ.suspDev q)‖ : ℂ) * (Circle.exp (Φ q.1.1) : ℂ) := by
    rw [norm_cz_suspDev, cz_suspDev, hΦ]; push_cast; field_simp
  refine ext_iff'.2 ⟨rfl, ?_⟩
  show _ = polarVec _ _
  symm
  refine polarVec_arctan ?_
  have h2 := adsConeLift_space (frameVec Δ F q)
  have h3 := kStrM_pos (-1 * Causal.Flat.minkQ (frameVec Δ F q))
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos h3, norm_frameVec_snd]
  have h4 : (⟨(kStrM (-1 * Causal.Flat.minkQ (frameVec Δ F q)) • (frameVec Δ F q).2) 0, (kStrM (-1 * Causal.Flat.minkQ (frameVec Δ F q)) • (frameVec Δ F q).2) 1⟩ : ℂ) =
      (kStrM (-1 * Causal.Flat.minkQ (frameVec Δ F q)) : ℂ) * F.cz (Δ.suspDev q) := by
    apply Complex.ext <;> simp [TFrame.cz, frameVec]
  rw [h4]; conv_lhs => rw [h1]
  push_cast; ring

/-- The invariance under the deck translations. -/
theorem frameVec_add_int (n : ℤ) (s : ℝ) (τ : Icc (0 : ℝ) Real.pi) (r : ℝ≥0) :
    (frameVec Δ F ((s + n, τ), r)).1 = (frameVec Δ F ((s, τ), r)).1 ∧ ‖(frameVec Δ F ((s + n, τ), r)).2‖ = ‖(frameVec Δ F ((s, τ), r)).2‖ := by
  obtain ⟨u, hu, hrot⟩ := F.exists_rot Δ.hol
  have h1 : Function.Periodic (fun s => F.ta (Δ.vlift s)) 1 := fun s => by simp only [Δ.vlift_add_one]; exact (hrot _).1
  have h2 : Function.Periodic (fun s => ‖F.cz (Δ.vlift s)‖) 1 := fun s => by simp only [Δ.vlift_add_one]; rw [(hrot _).2, norm_mul, hu, one_mul]
  have h1 := h1.int_mul n s
  have h2 := h2.int_mul n s
  rw [mul_one] at h1 h2
  rw [frameVec_fst, frameVec_fst, norm_frameVec_snd, norm_frameVec_snd, ta_suspDev, ta_suspDev, norm_cz_suspDev, norm_cz_suspDev]
  simp only at h1 h2 ⊢
  rw [h1, h2]; exact ⟨rfl, rfl⟩

/-- **The map to `𝒫_θ` in coordinates**: `[[E s, τ], r]` goes to the point of static time and distance those of the point of `ũAdS₃` over its vector, of direction `Φ s` modulo `θ`. -/
def toParticle (Φ : ℝ → ℝ) (θ : ℝ) (q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) : ParticleSpace θ :=
  ((adsConeLift 1 (frameVec Δ F q)).angle, SphHemiCone.mk ⟨rayDist Δ F q, (Φ q.1.1 : AddCircle θ), rayDist_nonneg Δ F q, rayDist_lt Δ F q⟩)

theorem continuous_frameVec : Continuous (frameVec Δ F) := F.continuous_co.comp Δ.continuous_suspDev

theorem continuous_toParticle {θ : ℝ} (hc : Continuous Φ) : Continuous (toParticle Δ F Φ θ) := by
  have h0 : ∀ u : ℝ, 0 ≤ Real.arctan |u| := fun u => Real.arctan_nonneg.2 (abs_nonneg _)
  have h := SphHemiCone.continuous_mk_polar (α := θ) (f := fun u => Real.arctan |u|) (by fun_prop) h0 fun u => Real.arctan_lt_pi_div_two _
  have h1 := (continuous_adsConeLift 1).comp (continuous_frameVec Δ F)
  have h2 := h.comp (f := fun q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0 => (‖(adsConeLift 1 (frameVec Δ F q)).space‖, ((Φ q.1.1 : ℝ) : AddCircle θ)))
    ((continuous_space.comp h1).norm.prodMk ((AddCircle.continuous_mk' θ).comp (hc.comp continuous_fst.fst)))
  refine (continuous_angle.comp h1).prodMk (h2.congr fun q => ?_)
  show SphHemiCone.mk _ = SphHemiCone.mk _
  congr 1
  refine SphHemiConePoint.ext ?_ rfl
  show Real.arctan |‖_‖| = _
  rw [abs_norm]; rfl

variable {c θ : ℝ} (hΦ1 : ∀ s, Φ (s + 1) = Φ s + c) (hΦi : Function.Injective Φ) (hcθ : θ = |c|)

theorem suspDev_injective : Function.Injective fun v : 𝕄 => adsConeLift 1 (F.co v) := fun _ _ h =>
  (((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)).injective (adsConeLift_injective (Or.inl rfl) h)

include hΦ1 in
theorem angle_add_int (n : ℤ) (s : ℝ) : Φ (s + n) = Φ s + n * c := by
  have h : Function.Periodic (fun s => Φ s - s * c) 1 := fun s => by simp only [hΦ1]; ring
  have := h.int_mul n s
  simp only [mul_one] at this
  linarith

include hΦ1 hcθ in
theorem coe_angle_add_int (n : ℤ) (s : ℝ) : ((Φ (s + n) : ℝ) : AddCircle θ) = Φ s := by
  rw [angle_add_int hΦ1, AddCircle.coe_add]
  rw [show (((n : ℝ) * c : ℝ) : AddCircle θ) = 0 from ?_, add_zero]
  rw [AddCircle.coe_eq_zero_iff, hcθ]
  rcases abs_choice c with h | h <;> rw [h]
  · exact ⟨n, by simp⟩
  · exact ⟨-n, by simp⟩

include hΦ hΦ1 hΦi hcθ in
/-- **The fibres**: two coordinates have the same point of `e(𝔢(L))` iff they have the same image in `𝒫_θ`. -/
theorem suspPt_eq_iff_toParticle (q q' : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) : Δ.suspPt q = Δ.suspPt q' ↔ toParticle Δ F Φ θ q = toParticle Δ F Φ θ q' := by
  have hsing : ∀ q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0, (q.2 : ℝ) * Real.sin q.1.2 = 0 ↔ q.2 = 0 ∨ (q.1.2 : ℝ) = 0 ∨ (q.1.2 : ℝ) = Real.pi := fun q => by
    rw [mul_eq_zero, NNReal.coe_eq_zero]
    refine or_congr Iff.rfl ⟨fun h => ?_, ?_⟩
    · by_contra hn
      rw [not_or] at hn
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne q.1.2.2.1 (Ne.symm hn.1)) (lt_of_le_of_ne q.1.2.2.2 hn.2)).ne' h
    · rintro (h | h) <;> rw [h] <;> simp
  constructor
  · intro h
    rcases (Δ.suspPt_eq_iff _ _).1 h with ⟨h1, h2⟩ | ⟨h1, ⟨⟨n, hn⟩, h2⟩ | h2⟩
    · have hv : Δ.suspDev q = Δ.suspDev q' := by simp [GammaLinkCircle.DevData.suspDev, h1, h2]
      have hu : frameVec Δ F q = frameVec Δ F q' := congrArg F.co hv
      refine Prod.ext (by show (adsConeLift 1 _).angle = (adsConeLift 1 _).angle; rw [hu]) (mk_eq_mk_iff_dir.2 ⟨by show rayDist _ _ _ = rayDist _ _ _; rw [rayDist, rayDist, hu], Or.inl ?_⟩)
      exact (rayDist_eq_zero_iff Δ F q).2 (by rw [h1]; simp)
    · obtain ⟨⟨s, τ⟩, r⟩ := q
      obtain ⟨⟨s', τ'⟩, r'⟩ := q'
      simp only at h1 h2 hn
      subst h1 h2 hn
      obtain ⟨k1, k2⟩ := frameVec_add_int Δ F n s τ r
      obtain ⟨k3, k4⟩ := adsConeLift_congr k1 k2
      exact Prod.ext k3.symm (mk_eq_mk_iff_dir.2 ⟨by show Real.arctan _ = Real.arctan _; rw [k4], Or.inr (coe_angle_add_int hΦ1 hcθ n s).symm⟩)
    · have hv : Δ.suspDev q = Δ.suspDev q' := by
        rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> simp [GammaLinkCircle.DevData.suspDev, arcVec, h1, h2, h3]
      have hu : frameVec Δ F q = frameVec Δ F q' := congrArg F.co hv
      refine Prod.ext (by show (adsConeLift 1 _).angle = (adsConeLift 1 _).angle; rw [hu]) (mk_eq_mk_iff_dir.2 ⟨by show rayDist _ _ _ = rayDist _ _ _; rw [rayDist, rayDist, hu], Or.inl ?_⟩)
      exact (rayDist_eq_zero_iff Δ F q).2 ((hsing q).2 (Or.inr (h2.imp And.left And.left)))
  · intro h
    -- reduction to one parameter `s`
    have key : ∀ q q' : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0, q.1.1 = q'.1.1 → toParticle Δ F Φ θ q = toParticle Δ F Φ θ q' → Δ.suspPt q = Δ.suspPt q' := fun q q' hs h => by
      refine Δ.suspPt_eq_of_suspDev_eq_of_injOn (S := {q.1.1}) (injOn_singleton _ _) rfl hs.symm (suspDev_injective F ?_)
      show adsConeLift 1 (frameVec Δ F q) = adsConeLift 1 (frameVec Δ F q')
      have h1 := congrArg Prod.fst h
      have h2 := (mk_eq_mk_iff_dir.1 (congrArg Prod.snd h)).1
      rw [adsConeLift_frameVec Δ F hΦ, adsConeLift_frameVec Δ F hΦ q', hs]
      exact congrArg₂ (fun a b => adsPolar a b _) h1 h2
    obtain ⟨h2, h3⟩ := mk_eq_mk_iff_dir.1 (congrArg Prod.snd h)
    have h2 : rayDist Δ F q = rayDist Δ F q' := h2
    rcases h3 with h3 | h3
    · have h3 : rayDist Δ F q = 0 := h3
      have h4 := (hsing q').1 ((rayDist_eq_zero_iff Δ F q').1 (h2 ▸ h3))
      have e : Δ.suspPt q' = Δ.suspPt ((q.1.1, q'.1.2), q'.2) := (Δ.suspPt_eq_iff _ _).2 (by
        rcases h4 with h4 | h4 | h4
        · exact Or.inl ⟨h4, h4⟩
        · exact Or.inr ⟨rfl, Or.inr (Or.inl ⟨h4, h4⟩)⟩
        · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨h4, h4⟩)⟩)
      rw [e]
      have hv : Δ.suspDev ((q.1.1, q'.1.2), q'.2) = Δ.suspDev q' := by
        have h5 := (rayDist_eq_zero_iff Δ F q').1 (h2 ▸ h3)
        rw [Δ.suspDev_of_eq_zero h5, Δ.suspDev_of_eq_zero (q := ((q.1.1, q'.1.2), q'.2)) h5]
      refine key _ _ rfl (h.trans ?_)
      have hu : frameVec Δ F ((q.1.1, q'.1.2), q'.2) = frameVec Δ F q' := congrArg F.co hv
      exact Prod.ext (by show (adsConeLift 1 _).angle = (adsConeLift 1 _).angle; rw [hu]) (mk_eq_mk_iff_dir.2 ⟨by show rayDist _ _ _ = rayDist _ _ _; rw [rayDist, rayDist, hu], Or.inl (h2.symm.trans h3)⟩)
    · have h3 : ((Φ q.1.1 : ℝ) : AddCircle θ) = ((Φ q'.1.1 : ℝ) : AddCircle θ) := h3
      obtain ⟨n, hn⟩ : ∃ n : ℤ, q'.1.1 = q.1.1 + n := by
        rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff, hcθ] at h3
        obtain ⟨m, hm⟩ := h3
        rw [zsmul_eq_mul] at hm
        rcases abs_choice c with h | h <;> rw [h] at hm
        · exact ⟨m, hΦi (by rw [angle_add_int hΦ1]; linarith)⟩
        · exact ⟨-m, hΦi (by rw [angle_add_int hΦ1]; push_cast; linarith)⟩
      have e : Δ.suspPt q = Δ.suspPt ((q'.1.1, q.1.2), q.2) := (Δ.suspPt_eq_iff _ _).2 (Or.inr ⟨rfl, Or.inl ⟨⟨n, hn⟩, rfl⟩⟩)
      rw [e]
      refine key _ _ rfl (Eq.trans ?_ h)
      obtain ⟨⟨s, τ⟩, r⟩ := q
      simp only at hn ⊢
      rw [hn]
      obtain ⟨k1, k2⟩ := frameVec_add_int Δ F n s τ r
      obtain ⟨k3, k4⟩ := adsConeLift_congr k1 k2
      exact Prod.ext k3 (mk_eq_mk_iff_dir.2 ⟨by show Real.arctan _ = Real.arctan _; rw [k4], Or.inr (coe_angle_add_int hΦ1 hcθ n s)⟩)

/-- **The part of `𝒫_θ` covered by `e(Σ_θ)`**: `|t| < π` and `x₀ = cos t / cos σ > −1`, the analogue of `E(p)`, l.637–638. -/
def coneDomain (θ : ℝ) : Set (ParticleSpace θ) := {z | |z.1| < Real.pi ∧ -1 < Real.cos z.1 / Real.cos (rad z.2)}

theorem continuous_cos_div (θ : ℝ) : Continuous fun z : ParticleSpace θ => Real.cos z.1 / Real.cos (rad z.2) :=
  (Real.continuous_cos.comp continuous_fst).div (Real.continuous_cos.comp (continuous_rad.comp continuous_snd)) fun z =>
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg z.2, Real.pi_pos], rad_lt _⟩).ne'

theorem isOpen_coneDomain (θ : ℝ) : IsOpen (coneDomain θ) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_const (continuous_cos_div θ))

theorem adsPolar_mem_sheet_iff {t σ φ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < Real.pi / 2) : adsPolar t σ φ ∈ adsConeSheet 1 ↔ |t| < Real.pi ∧ -1 < Real.cos t / Real.cos σ := by
  show |t - Real.arccos 1| < Real.pi ∧ -1 < 1 * (adsRad (polarVec σ φ) * Real.cos t) ↔ _
  rw [Real.arccos_one, sub_zero, adsRad_polarVec h0 h1, one_mul, one_div, div_eq_inv_mul]

include hΦ in
theorem toParticle_mem (q) : toParticle Δ F Φ θ q ∈ coneDomain θ := by
  have h := adsConeLift_mem (Or.inl rfl) (frameVec Δ F q)
  rw [adsConeLift_frameVec Δ F hΦ, adsPolar_mem_sheet_iff (rayDist_nonneg _ _ _) (rayDist_lt _ _ _)] at h
  exact ⟨h.1, by show -1 < Real.cos _ / Real.cos (rad (SphHemiCone.mk _)); rw [rad_mk]; exact h.2⟩

include hΦ hΦ1 hcθ in
/-- **Every point of the domain is reached**, with `s` in one period. -/
theorem exists_toParticle_eq (hθ : 0 < θ) (hc : Continuous Φ) {z : ParticleSpace θ} (hz : z ∈ coneDomain θ) : ∃ s ∈ Icc (0 : ℝ) 1, ∃ τ r, toParticle Δ F Φ θ ((s, τ), r) = z := by
  obtain ⟨t, x⟩ := z
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨hz1, hz2⟩ := hz
  have hz2 : -1 < Real.cos t / Real.cos (rad (SphHemiCone.mk p)) := hz2
  rw [rad_mk] at hz2
  haveI : Fact (0 < θ) := ⟨hθ⟩
  obtain ⟨s, hs, hsp⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ((Φ s : ℝ) : AddCircle θ) = p.θ := by
    have h01 := hΦ1 0
    rw [zero_add] at h01
    obtain ⟨φ, hφ, h⟩ : p.θ ∈ ((↑) : ℝ → AddCircle θ) '' Icc (min (Φ 0) (Φ 1)) (min (Φ 0) (Φ 1) + θ) := by rw [AddCircle.coe_image_Icc_eq]; trivial
    have hI : φ ∈ uIcc (Φ 0) (Φ 1) := by
      show φ ∈ Icc (min (Φ 0) (Φ 1)) (max (Φ 0) (Φ 1))
      refine ⟨hφ.1, hφ.2.trans (le_of_eq ?_)⟩
      rw [h01, hcθ]
      rcases le_total 0 c with h | h
      · rw [abs_of_nonneg h, min_eq_left (by linarith), max_eq_right (by linarith)]
      · rw [abs_of_nonpos h, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hc.continuousOn hI
    exact ⟨s, by rwa [uIcc_of_le zero_le_one] at hs, h⟩
  have hw := (adsPolar_mem_sheet_iff (φ := Φ s) p.σ_nonneg p.σ_lt).2 ⟨hz1, hz2⟩
  obtain ⟨u, hu⟩ := (adsConeHomeo (η := 1) (Or.inl rfl)).surjective ⟨_, hw⟩
  have hu : adsConeLift 1 u = adsPolar t p.σ (Φ s) := congrArg Subtype.val hu
  -- the space coordinate of `u` has the direction `Φ s`
  have hm := kStrM_pos (-1 * Causal.Flat.minkQ u)
  have hz0 := norm_pos_iff.2 (Δ.cz_vlift_ne F s)
  have hu2 : kStrM (-1 * Causal.Flat.minkQ u) • u.2 = polarVec p.σ (Φ s) := by rw [← adsConeLift_space, hu]; rfl
  set b : ℝ := (kStrM (-1 * Causal.Flat.minkQ u))⁻¹ * Real.tan p.σ / ‖F.cz (Δ.vlift s)‖ with hb
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg (inv_nonneg.2 hm.le) (Real.tan_nonneg_of_nonneg_of_le_pi_div_two p.σ_nonneg p.σ_lt.le)) hz0.le
  set a : ℝ := (u.1 - b * F.ta (Δ.vlift s)) / F.κ with ha
  obtain ⟨τ, r, h1, h2⟩ := GammaLinkCircle.DevData.exists_polar a hb0
  have hv : frameVec Δ F ((s, τ), r) = u := by
    refine Prod.ext ?_ ?_
    · rw [frameVec_fst, ta_suspDev]
      have : (r : ℝ) * (Real.cos τ * F.κ + Real.sin τ * F.ta (Δ.vlift s)) = a * F.κ + b * F.ta (Δ.vlift s) := by rw [← h1, ← h2]; ring
      refine this.trans ?_
      rw [ha, div_mul_cancel₀ _ F.hκ]; ring
    · have h3 : (⟨u.2 0, u.2 1⟩ : ℂ) = (b : ℂ) * F.cz (Δ.vlift s) := by
        have h4 : u.2 = (kStrM (-1 * Causal.Flat.minkQ u))⁻¹ • polarVec p.σ (Φ s) := by rw [← hu2, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
        have h5 : (⟨u.2 0, u.2 1⟩ : ℂ) = ((kStrM (-1 * Causal.Flat.minkQ u))⁻¹ : ℝ) * (((Real.tan p.σ : ℝ) : ℂ) * (Circle.exp (Φ s) : ℂ)) := by
          rw [h4, polarVec_eq]
          apply Complex.ext <;> simp
        have h0 : (‖F.cz (Δ.vlift s)‖ : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
        rw [h5, hΦ, hb]; push_cast; field_simp
      have h6 : F.cz (Δ.suspDev ((s, τ), r)) = ⟨u.2 0, u.2 1⟩ := by rw [cz_suspDev, h3]; exact congrArg (fun x : ℝ => (x : ℂ) * _) h1
      ext i; fin_cases i
      · exact congrArg Complex.re h6
      · exact congrArg Complex.im h6
  refine ⟨s, hs, τ, r, Prod.ext ?_ (mk_eq_mk_iff_dir.2 ⟨?_, Or.inr hsp⟩)⟩
  · show (adsConeLift 1 (frameVec Δ F _)).angle = t
    rw [hv, hu]; rfl
  · show Real.arctan ‖(adsConeLift 1 (frameVec Δ F _)).space‖ = p.σ
    rw [hv, hu]
    show Real.arctan ‖polarVec p.σ (Φ s)‖ = _
    rw [norm_polarVec p.σ_nonneg p.σ_lt, Real.arctan_tan (by linarith [p.σ_nonneg, Real.pi_pos]) p.σ_lt]

/-- The time and space components, in the frame, recovered from the image in `𝒫_θ`. -/
def recover (z : ParticleSpace θ) : ℝ × ℝ :=
  (2 / (1 + min (Real.cos z.1 / Real.cos (rad z.2)) 1)) • (Real.sin z.1 / Real.cos (rad z.2), Real.tan (rad z.2))

theorem continuousOn_recover : ContinuousOn (recover (θ := θ)) (coneDomain θ) := by
  have hσ : Continuous fun z : ParticleSpace θ => rad z.2 := continuous_rad.comp continuous_snd
  have h0 : ∀ z : ParticleSpace θ, Real.cos (rad z.2) ≠ 0 := fun z => (Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg z.2, Real.pi_pos], rad_lt _⟩).ne'
  refine ContinuousOn.smul (continuousOn_const.div (continuous_const.add ((continuous_cos_div θ).min continuous_const)).continuousOn fun z hz => (one_add_min_pos hz.2).ne') (Continuous.continuousOn ?_)
  refine ((Real.continuous_sin.comp continuous_fst).div (Real.continuous_cos.comp hσ) h0).prodMk ?_
  exact continuous_iff_continuousAt.2 fun z => ContinuousAt.comp_of_eq (g := Real.tan) (f := fun z : ParticleSpace θ => rad z.2) (Real.continuousAt_tan.2 (h0 z)) hσ.continuousAt rfl

theorem kStraightInv_adsPolar {t σ : ℝ} (φ : ℝ) (h0 : 0 ≤ σ) (h1 : σ < Real.pi / 2) (h : -1 < Real.cos t / Real.cos σ) :
    (kStraightInv (adsCoverMap (adsPolar t σ φ))).1 = 2 / (1 + min (Real.cos t / Real.cos σ) 1) * (Real.sin t / Real.cos σ) ∧
      ‖(kStraightInv (adsCoverMap (adsPolar t σ φ))).2‖ = 2 / (1 + min (Real.cos t / Real.cos σ) 1) * Real.tan σ := by
  have hr := adsRad_polarVec (φ := φ) h0 h1
  have hn := norm_polarVec (φ := φ) h0 h1
  have e1 : (adsCoverMap (adsPolar t σ φ)).1 = Real.cos t / Real.cos σ := by
    show adsRad (polarVec _ _) * Real.cos t = _
    rw [hr, one_div, div_eq_inv_mul]
  have e2 : (adsCoverMap (adsPolar t σ φ)).2.1 = Real.sin t / Real.cos σ := by
    show adsRad (polarVec _ _) * Real.sin t = _
    rw [hr, one_div, div_eq_inv_mul]
  rw [kStraightInv, e1]
  constructor
  · rw [Prod.smul_fst, smul_eq_mul, e2]
  · rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos (one_add_min_pos h))]
    exact congrArg _ hn

include hΦ in
theorem recover_toParticle (q) : recover (toParticle Δ F Φ θ q) = (q.2 : ℝ) • (Real.cos q.1.2 * F.κ + Real.sin q.1.2 * F.ta (Δ.vlift q.1.1), Real.sin q.1.2 * ‖F.cz (Δ.vlift q.1.1)‖) := by
  have h1 : frameVec Δ F q = kStraightInv (adsCoverMap (adsPolar (adsConeLift 1 (frameVec Δ F q)).angle (rayDist Δ F q) (Φ q.1.1))) := by
    rw [← adsConeLift_frameVec Δ F hΦ, adsCoverMap_adsConeLift (Or.inl rfl), one_smul, kStraightInv_kStraight]
  have hrad : rad (toParticle Δ F Φ θ q).2 = rayDist Δ F q := rad_mk _
  have h3 := (toParticle_mem Δ F hΦ (θ := θ) q).2
  rw [hrad] at h3
  obtain ⟨h4, h5⟩ := kStraightInv_adsPolar (Φ q.1.1) (rayDist_nonneg Δ F q) (rayDist_lt Δ F q) h3
  have h4 := (congrArg Prod.fst h1).trans h4
  have h5 := (congrArg (fun u : 𝕄 => ‖u.2‖) h1).trans h5
  rw [frameVec_fst, ta_suspDev] at h4
  simp only [norm_frameVec_snd, norm_cz_suspDev] at h5
  rw [recover, hrad]
  refine Prod.ext ?_ ?_
  · rw [Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul, ← h4]
  · rw [Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul, ← h5, mul_assoc]

include hΦ hΦ1 hcθ in
/-- **One period of the coordinates is a quotient map onto the domain.** -/
theorem isQuotientMap_period (hθ : 0 < θ) (hc : Continuous Φ) :
    IsQuotientMap fun q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) Real.pi) × ℝ≥0 => (⟨toParticle Δ F Φ θ (GammaLinkCircle.DevData.periodIncl 0 q), toParticle_mem Δ F hΦ _⟩ : coneDomain θ) := by
  have hcont : Continuous fun q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) Real.pi) × ℝ≥0 => (⟨toParticle Δ F Φ θ (GammaLinkCircle.DevData.periodIncl 0 q), toParticle_mem Δ F hΦ _⟩ : coneDomain θ) :=
    ((continuous_toParticle Δ F hc).comp (GammaLinkCircle.DevData.continuous_periodIncl 0)).subtype_mk _
  have hp := isProperMap_of_comp_of_t2 hcont (continuousOn_iff_continuous_restrict.1 continuousOn_recover) (by
    have hv : Continuous fun x : Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) Real.pi => ((Real.cos x.2 * F.κ + Real.sin x.2 * F.ta (Δ.vlift x.1), Real.sin x.2 * ‖F.cz (Δ.vlift x.1)‖) : ℝ × ℝ) := by
      have h1 := F.continuous_ta.comp Δ.continuous_vlift
      have h2 := Δ.continuous_cz_vlift F
      have h1' : Continuous fun x : Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) Real.pi => F.ta (Δ.vlift x.1) := h1.comp (continuous_subtype_val.comp continuous_fst)
      have h2' : Continuous fun x : Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) Real.pi => F.cz (Δ.vlift x.1) := h2.comp (continuous_subtype_val.comp continuous_fst)
      fun_prop
    have h0 : ∀ x : Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) Real.pi, ((Real.cos x.2 * F.κ + Real.sin x.2 * F.ta (Δ.vlift x.1), Real.sin x.2 * ‖F.cz (Δ.vlift x.1)‖) : ℝ × ℝ) ≠ 0 := fun x h => by
      have h1 : Real.cos x.2 * F.κ + Real.sin x.2 * F.ta (Δ.vlift x.1) = 0 := congrArg Prod.fst h
      have h2 : Real.sin x.2 * ‖F.cz (Δ.vlift x.1)‖ = 0 := congrArg Prod.snd h
      have h3 := (mul_eq_zero.1 h2).resolve_right (norm_ne_zero_iff.2 (Δ.cz_vlift_ne F _))
      rw [h3, zero_mul, add_zero] at h1
      have h4 := (mul_eq_zero.1 h1).resolve_right F.hκ
      have := Real.sin_sq_add_cos_sq (x.2 : ℝ)
      rw [h3, h4] at this; norm_num at this
    have h := isProperMap_smul_of_ne_zero (V := ℝ × ℝ) hv h0
    have e : (coneDomain θ).restrict recover ∘ (fun q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) Real.pi) × ℝ≥0 => (⟨toParticle Δ F Φ θ (GammaLinkCircle.DevData.periodIncl 0 q), toParticle_mem Δ F hΦ _⟩ : coneDomain θ)) =
        fun q => (q.2 : ℝ) • ((Real.cos q.1.2 * F.κ + Real.sin q.1.2 * F.ta (Δ.vlift q.1.1), Real.sin q.1.2 * ‖F.cz (Δ.vlift q.1.1)‖) : ℝ × ℝ) := funext fun q => recover_toParticle Δ F hΦ _
    rw [e]; exact h)
  refine hp.isClosedMap.isQuotientMap hcont ?_
  rintro ⟨z, hz⟩
  obtain ⟨s, hs, τ, r, h⟩ := exists_toParticle_eq Δ F hΦ hΦ1 hcθ hθ hc hz
  exact ⟨((⟨s, by rwa [zero_add]⟩, τ), r), Subtype.ext h⟩

include hΦ hΦ1 hΦi hcθ in
/-- **The open embedding `e(𝔢(L_θ)) → 𝒫_θ`** given by the coordinates; its image is `{|t| < π, cos t / cos σ > −1}`. -/
theorem exists_openEmbedding (hθ : 0 < θ) (hc : Continuous Φ) :
    ∃ j : Susp (BiSusp L) → ParticleSpace θ, IsOpenEmbedding j ∧ range j = coneDomain θ ∧ ∀ q, j (Δ.suspPt q) = toParticle Δ F Φ θ q := by
  have hq := isQuotientMap_period Δ F hΦ hΦ1 hcθ hθ hc
  let H := Δ.periodHomeo 0 hq fun q q' => (suspPt_eq_iff_toParticle Δ F hΦ hΦ1 hΦi hcθ _ _).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine ⟨Subtype.val ∘ H, (isOpen_coneDomain θ).isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding, by rw [range_comp, H.range_coe, image_univ, Subtype.range_coe], fun q => ?_⟩
  obtain ⟨q', h⟩ := (Δ.isQuotientMap_suspPt_period 0).surjective (Δ.suspPt q)
  have h : Δ.suspPt (GammaLinkCircle.DevData.periodIncl 0 q') = Δ.suspPt q := h
  rw [← h]
  refine (congrArg Subtype.val (Δ.periodHomeo_suspPt 0 hq _ q')).trans ?_
  exact (suspPt_eq_iff_toParticle Δ F hΦ hΦ1 hΦi hcθ _ _).1 h

theorem surjective_suspPt (Δ : C.DevData) : Function.Surjective Δ.suspPt := fun z => by
  obtain ⟨q, hq⟩ := (Δ.isQuotientMap_suspPt_period 0).surjective z
  exact ⟨_, hq⟩

theorem suspPt_mem_sing_iff (κ : ℝ) (q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) : Δ.suspPt q ∈ (Δ.liftedSusp.kSuspStructure κ).sing ↔ (q.2 : ℝ) * Real.sin q.1.2 = 0 := by
  rcases eq_zero_or_pos q.2 with h | h
  · exact iff_of_true (Or.inl (show q.2 = 0 from h)) (by rw [h]; simp)
  · refine (Δ.liftedSusp.mk_mem_kSuspSing_iff (q := (BiSusp.mk (Δ.E q.1.1) q.1.2, q.2)) h).trans ?_
    show BiSusp.mk (Δ.E q.1.1) q.1.2 ∈ BiSusp.poles L ↔ _
    have hr : (q.2 : ℝ) ≠ 0 := (NNReal.coe_pos.2 h).ne'
    rw [mul_eq_zero, or_iff_right hr, ← not_iff_not, BiSusp.notMem_poles_iff, BiSusp.ht_mk]
    refine ⟨fun h1 => (Real.sin_pos_of_pos_of_lt_pi h1.1 h1.2).ne', fun h1 => ⟨lt_of_le_of_ne q.1.2.2.1 fun h2 => h1 ?_, lt_of_le_of_ne q.1.2.2.2 fun h2 => h1 ?_⟩⟩
    · rw [← h2, Real.sin_zero]
    · rw [h2, Real.sin_pi]

include hΦ in
/-- **It is an isometric embedding of record**, for the structure of `𝒫_θ`. -/
theorem isIsometricEmbedding_of_coord [Fact (0 < θ)] (hc : Continuous Φ) {j : Susp (BiSusp L) → ParticleSpace θ} (hj : IsOpenEmbedding j) (h : ∀ q, j (Δ.suspPt q) = toParticle Δ F Φ θ q) :
    (Δ.liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j := by
  haveI := C.nonempty
  haveI : Nonempty (Susp (BiSusp L)) := ⟨Δ.suspPt ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), 0)⟩
  have hs : ∀ q, j (Δ.suspPt q) ∈ (particleStructure θ).sing ↔ Δ.suspPt q ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun q => by
    rw [suspPt_mem_sing_iff, h, mem_particle_sing_iff, ← rayDist_eq_zero_iff Δ F]
    show rad (SphHemiCone.mk _) = 0 ↔ _
    rw [rad_mk]
  refine ⟨hj.toOpenPartialHomeomorph j, rfl, rfl, fun x _ => ?_, fun x _ hx e he hxe e' he' hxe' => ?_⟩
  · obtain ⟨q, rfl⟩ := surjective_suspPt Δ x
    exact hs q
  · obtain ⟨q, rfl⟩ := surjective_suspPt Δ x
    have hxe' : j (Δ.suspPt q) ∈ e'.source := hxe'
    show ∃ g : kGroup (-1) 2, ∀ᶠ y in 𝓝 (Δ.suspPt q), e' (j y) = g • e y
    rw [suspPt_mem_sing_iff] at hx
    have hpos : 0 < (q.2 : ℝ) * Real.sin q.1.2 := lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg q) (Ne.symm hx)
    have hr : 0 < q.2 := by
      rcases eq_zero_or_pos q.2 with h | h
      · rw [h] at hx; simp at hx
      · exact h
    have h0 : 0 < (q.1.2 : ℝ) := lt_of_le_of_ne q.1.2.2.1 fun h => hx (by rw [← h]; simp)
    have h1 : (q.1.2 : ℝ) < Real.pi := lt_of_le_of_ne q.1.2.2.2 fun h => hx (by rw [h]; simp)
    obtain ⟨g, hg⟩ := GammaLinkCircle.DevData.eventually_kChart_lift (Δ := Δ) (κ := -1) he (X := (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) (ŝ := fun q => q.1.1) (by fun_prop) (τ := fun q => q.1.2) (ρ := fun q => q.2) (x₀ := q) hxe
    obtain ⟨φ₀, e₂, he₂, rfl⟩ := he'
    rw [h] at hxe'
    have hd : ∀ᶠ q' in 𝓝 q, SphHemiCone.dirOf (toParticle Δ F Φ θ q').2 = ((Φ q'.1.1 : ℝ) : AddCircle θ) := by
      have hc1 : Continuous fun q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0 => (q.2 : ℝ) * Real.sin q.1.2 := by fun_prop
      filter_upwards [hc1.continuousAt.eventually (lt_mem_nhds hpos)] with q' h2
      exact dirOf_mk (p := ⟨rayDist Δ F q', (Φ q'.1.1 : AddCircle θ), rayDist_nonneg Δ F q', rayDist_lt Δ F q'⟩) (lt_of_le_of_ne (rayDist_nonneg _ _ _) fun h3 => h2.ne' ((rayDist_eq_zero_iff Δ F q').1 h3.symm))
    obtain ⟨g', hg'⟩ := exists_chart_reading (F := toParticle Δ F Φ θ) (ψ := fun q => Φ q.1.1) (q₀ := q) (continuous_toParticle Δ F hc).continuousAt (hc.comp continuous_fst.fst).continuousAt hd he₂ hxe'
    refine ⟨g' * kLinGroup (-1) 2 F.A⁻¹ * (kLinGroup (-1) 2 (g : Causal.Flat.lorentz 2))⁻¹, ?_⟩
    rw [Δ.nhds_suspPt hr h0 h1, eventually_map]
    filter_upwards [hg, hg'] with q' h2 h3
    rw [h q', h3]
    have h4 : e (Δ.suspPt q') = kLinGroup (-1) 2 (g : Causal.Flat.lorentz 2) • (⟨kStraight (-1) (Δ.suspDev q'), kE_subset _ (kStraight_mem_kE _ _)⟩ : kModel (-1) 2) := Subtype.ext h2
    rw [h4, mul_smul, mul_smul, inv_smul_smul]
    congr 1
    apply Subtype.ext
    show adsCoverMap (adsPolar _ (rad (SphHemiCone.mk _)) _) = kLin ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight (-1) (Δ.suspDev q'))
    rw [rad_mk, ← kStraight_lorentz (-1) (F.A⁻¹).2]
    have h5 := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) (frameVec Δ F q')
    rw [one_smul] at h5
    exact (congrArg adsCoverMap (adsConeLift_frameVec Δ F hΦ q')).symm.trans h5

/-- **The points of `ũAdS₃` over a vector which is not time-like** are those at static time at most the distance to the line. -/
theorem abs_angle_le_iff (u : 𝕄) : |(adsConeLift 1 u).angle| ≤ Real.arctan ‖(adsConeLift 1 u).space‖ ↔ 0 ≤ Causal.Flat.minkQ u := by
  have hπ := Real.pi_pos
  set t := (adsConeLift 1 u).angle with ht
  set y := (adsConeLift 1 u).space with hy
  have hmem := adsConeLift_mem (η := 1) (Or.inl rfl) u
  have ht1 : |t| < Real.pi := by have := hmem.1; rwa [Real.arccos_one, sub_zero] at this
  have hcov := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) u
  rw [one_smul] at hcov
  have hr := adsRad_pos y
  have hr2 := adsRad_sq y
  have hm := kStrM_pos (-1 * Causal.Flat.minkQ u)
  have h1 : adsRad y * Real.cos t = kStrX (-1 * Causal.Flat.minkQ u) := congrArg Prod.fst hcov
  have h2 : adsRad y * Real.sin t = kStrM (-1 * Causal.Flat.minkQ u) * u.1 := congrArg (fun q : KAmb 2 => q.2.1) hcov
  have h3 : ‖y‖ = kStrM (-1 * Causal.Flat.minkQ u) * ‖u.2‖ := by rw [hy, adsConeLift_space, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
  have hsin : Real.sin (Real.arctan ‖y‖) = ‖y‖ / adsRad y := by rw [Real.sin_arctan]; rfl
  have hQ : Causal.Flat.minkQ u = -u.1 ^ 2 + ‖u.2‖ ^ 2 := rfl
  have hiff : 0 ≤ Causal.Flat.minkQ u ↔ |Real.sin t| ≤ Real.sin (Real.arctan ‖y‖) := by
    rw [hsin, le_div_iff₀ hr, h3, mul_comm, ← abs_of_pos hr, ← abs_mul, h2, abs_mul, abs_of_pos hm, mul_le_mul_iff_right₀ hm, hQ]
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    constructor <;> intro h <;> linarith
  have ha0 := Real.arctan_nonneg.2 (norm_nonneg y)
  have ha1 := Real.arctan_lt_pi_div_two ‖y‖
  have hst : |Real.sin t| = Real.sin |t| := (Real.abs_sin_eq_sin_abs_of_abs_le_pi ht1.le)
  constructor
  · intro h
    rw [hiff, hst]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg t]) ha1.le h
  · intro h
    have hcos : 0 < Real.cos |t| := by
      have : 0 < adsRad y * Real.cos t := by
        rw [h1, kStrX_of_nonpos (by linarith)]
        exact Real.sqrt_pos.2 (by linarith)
      rw [Real.cos_abs]; exact pos_of_mul_pos_right this hr.le
    have ht2 : |t| < Real.pi / 2 := by
      by_contra hn
      exact absurd hcos (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hn) (by linarith)))
    rw [hiff, hst] at h
    exact (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [abs_nonneg t], ht2.le⟩ ⟨by linarith, ha1.le⟩).1 h

end Frame

/-- **The hyperbolic points of `𝔢(L)`** are those over a time-like vector. -/
theorem mem_hypPart_iff_minkQ (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (s : ℝ) (τ : Icc (0 : ℝ) Real.pi) :
    (BiSusp.mk (Δ.E s) τ ∈ Δ.suspStructure.hypPart true ∨ BiSusp.mk (Δ.E s) τ ∈ Δ.suspStructure.hypPart false) ↔ Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) τ) < 0 := by
  haveI := C.nonempty
  have hP : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hp
  by_cases hy : BiSusp.mk (Δ.E s) τ ∈ BiSusp.poles L
  · have hN : BiSusp.north L ∈ Δ.suspStructure.hypPart true := Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
    have hS : BiSusp.south L ∈ Δ.suspStructure.hypPart false := Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, HS.neg_mem_hypMinus_iff.2 hp⟩
    have h1 : (τ : ℝ) = 0 ∨ (τ : ℝ) = Real.pi := by have := hy; simpa [BiSusp.poles, BiSusp.ht_mk] using this
    refine iff_of_true ?_ ?_
    · rw [BiSusp.poles_eq] at hy
      rcases hy with h | h
      · exact Or.inl (h ▸ hN)
      · exact Or.inr (h ▸ hS)
    · rcases h1 with h | h <;> rw [h] <;> simpa [arcVec, Causal.Flat.minkQ_neg] using hP
  · obtain ⟨e, he, hye⟩ := Δ.suspStructure.exists_chart (x := BiSusp.mk (Δ.E s) τ) hy
    have h0 := BiSusp.notMem_poles_iff.1 hy
    rw [BiSusp.ht_mk] at h0
    obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he (ŝ := fun _ => s) continuous_const (τ := fun _ => τ) h0.1 h0.2 hye
    have hreg : ∀ b, BiSusp.mk (Δ.E s) τ ∈ Δ.suspStructure.hypPart b ↔ arcPt C.pt (Δ.vlift s) τ ∈ HS.piece 2 (hypPiece b) := fun b => by
      rw [← HS.smul_mem_piece_iff (g : Causal.Flat.lorentz 2), ← hg.self_of_nhds]
      exact ⟨fun h => (Δ.suspStructure.mem_regPiece_iff.1 (h.resolve_right fun h' => hy (Δ.suspStructure.singPiece_subset_sing _ h'))).2 e he hye, fun h => Or.inl ⟨e, he, hye, h⟩⟩
    have hne := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) τ
    have hQ : Causal.Flat.minkQ ((arcPt C.pt (Δ.vlift s) τ : HS 2) : 𝕄) < 0 ↔ Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) τ) < 0 := by
      have : ((arcPt C.pt (Δ.vlift s) τ : HS 2) : 𝕄) = ‖arcVec C.pt (Δ.vlift s) τ‖⁻¹ • arcVec C.pt (Δ.vlift s) τ := coe_rayNormalize _ hne
      rw [this, Causal.Flat.minkQ_smul]
      exact ⟨fun h => by by_contra hn; exact absurd h (not_lt.2 (mul_nonneg (sq_nonneg _) (not_lt.1 hn))), fun h => mul_neg_of_pos_of_neg (pow_pos (inv_pos.2 (norm_pos_iff.2 hne)) 2) h⟩
    rw [hreg, hreg, ← hQ]
    constructor
    · rintro (h | h) <;> exact minkQ_lt_zero_of_mem_hypPiece h
    · intro h
      rcases lt_or_gt_of_ne (HS.fst_ne_zero_of_minkQ_nonpos _ h.le) with h1 | h1
      · exact Or.inr ⟨by simpa using h1, by rwa [Causal.Flat.minkQ_neg]⟩
      · exact Or.inl ⟨h1, h⟩

/-- **`e(Σ_θ)` is an open part of `𝒫_θ`**, `Σ_θ = 𝔢(L)` for every circle `L` of cone angle `θ` over a point of `ℍ²₊`: an isometric embedding of record `j`, the vertex to the point `p = (0, c)` of the line; its image is `{|t| < π, cos t / cos σ > −1}`, the analogue of `E(p)` (l.637–638);
and the complement of the future and the past of the vertex is what goes to `{|t| ≤ σ}`. -/
theorem exists_particle_embedding {θ : ℝ} [Fact (0 < θ)] (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = θ) :
    ∃ j : Susp (BiSusp L) → ParticleSpace θ, (Δ.liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j ∧ (∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), j x = (0, apex)) ∧
      range j = coneDomain θ ∧ ∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), ∀ z, z ∈ offFutures Δ.liftedSusp x ↔ |(j z).1| ≤ rad (j z).2 := by
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece (b := true) hp)
  obtain ⟨Φ, c, hc, hΦ, hΦ1, hΦi, -, hcone⟩ := Δ.exists_angle F
  have hcθ : θ = |c| := hC.symm.trans hcone
  obtain ⟨j, h1, h2, h3⟩ := exists_openEmbedding Δ F hΦ hΦ1 hΦi hcθ Fact.out hc
  have hB := Δ.isLiftedSingularHSSurface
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
  refine ⟨j, isIsometricEmbedding_of_coord Δ F hΦ hc h1 h3, fun x hx => ?_, h2, fun x hx z => ?_⟩
  · obtain ⟨q, rfl⟩ := surjective_suspPt Δ x
    exact hv q hx
  · obtain ⟨q, rfl⟩ := surjective_suspPt Δ z
    rw [offFutures, LiftedSingularHSStructure.ownChronFuture_vertex hB hx, LiftedSingularHSStructure.ownChronPast_vertex hB hx, Δ.toSingular_liftedSusp, mem_compl_iff, mem_union,
      LiftedSingularHSStructure.mem_suspCone_iff, LiftedSingularHSStructure.mem_suspCone_iff, ← and_or_left]
    rcases eq_zero_or_pos q.2 with h | h
    · rw [hv q h]
      refine iff_of_true (fun h4 => (h4.1).ne' h) ?_
      show |(0 : ℝ)| ≤ rad apex
      rw [rad_eq_zero.2 rfl, abs_zero]
    · have h4 : (Δ.suspPt q).dir = BiSusp.mk (Δ.E q.1.1) q.1.2 := Susp.dir_mk_of_pos h
      have h5 : 0 < (Δ.suspPt q).r := h
      rw [h4, and_iff_right h5, mem_hypPart_iff_minkQ Δ hp, not_lt, h3]
      show _ ↔ |(adsConeLift 1 (frameVec Δ F q)).angle| ≤ rad (SphHemiCone.mk _)
      rw [rad_mk]
      refine Iff.trans ?_ (abs_angle_le_iff (frameVec Δ F q)).symm
      have h6 : Causal.Flat.minkQ (frameVec Δ F q) = (q.2 : ℝ) ^ 2 * Causal.Flat.minkQ (arcVec C.pt (Δ.vlift q.1.1) q.1.2) := by
        rw [← Causal.Flat.minkQ_smul]; exact Causal.Flat.lorentz.minkQ_apply (F.A⁻¹).2 _
      rw [h6]
      exact ⟨fun h7 => mul_nonneg (sq_nonneg _) h7, fun h7 => nonneg_of_mul_nonneg_right h7 (pow_pos (NNReal.coe_pos.2 h) 2)⟩

end Comparison

/-! ## 6. `𝒫_θ` is a singular AdS spacetime, singular along one time-like line of cone angle `θ` -/

section Spacetime

open AdSCover SphHemiCone

variable {θ : ℝ} [hθ : Fact (0 < θ)]

/-- The time translation of `𝒫_θ`, along the line. -/
def timeShift (θ a : ℝ) : ParticleSpace θ ≃ₜ ParticleSpace θ := (Homeomorph.addRight a).prodCongr (Homeomorph.refl _)

omit hθ in
theorem timeShift_apply (a : ℝ) (z : ParticleSpace θ) : timeShift θ a z = (z.1 + a, z.2) := rfl

theorem adsCover_adsPolar_add (a t σ φ : ℝ) : adsCover (adsPolar (t + a) σ φ) = (kRotElt a : kGroup (-1) 2) • adsCover (adsPolar t σ φ) := Subtype.ext (adsCover_adsRotLift a (adsPolar t σ φ))

/-- **The time translations are isometries of `𝒫_θ`.** -/
theorem isIsometricEmbedding_timeShift (a : ℝ) : (particleStructure θ).IsIsometricEmbedding (particleStructure θ) (timeShift θ a) := by
  refine ⟨(timeShift θ a).toOpenPartialHomeomorph, rfl, rfl, fun x _ => ?_, fun x _ hx => ?_⟩
  · rw [mem_particle_sing_iff, mem_particle_sing_iff]; rfl
  · rintro _ ⟨φ₀, e, he, rfl⟩ hxe _ ⟨φ₁, e', he', rfl⟩ hxe'
    have h1 : x.2 ∈ sector θ φ₀ (width θ) := mem_particleChart_source.1 (((particleChart θ φ₀).trans_source e ▸ hxe).1)
    have hc : ContinuousAt (fun w : ParticleSpace θ => secAngle φ₀ w.2) x := ContinuousAt.comp_of_eq (g := secAngle φ₀) (f := Prod.snd) (continuousAt_secAngle h1) continuous_snd.continuousAt rfl
    have hd : ∀ᶠ w : ParticleSpace θ in 𝓝 x, SphHemiCone.dirOf w.2 = ((secAngle φ₀ w.2 : ℝ) : AddCircle θ) := Eventually.of_forall fun w => (coe_secAngle φ₀ w.2).symm
    obtain ⟨g, hg⟩ := exists_chart_reading (F := id) continuousAt_id hc hd he hxe
    obtain ⟨g', hg'⟩ := exists_chart_reading (F := timeShift θ a) (timeShift θ a).continuous.continuousAt hc hd he' hxe'
    refine ⟨g' * (kRotElt a : kGroup (-1) 2) * g⁻¹, ?_⟩
    filter_upwards [hg, hg'] with w h2 h3
    have h2 : ((particleChart θ φ₀).trans e) w = g • adsCover (adsPolar w.1 (rad w.2) (secAngle φ₀ w.2)) := h2
    have h3 : ((particleChart θ φ₁).trans e') (timeShift θ a w) = g' • adsCover (adsPolar (w.1 + a) (rad w.2) (secAngle φ₀ w.2)) := h3
    show ((particleChart θ φ₁).trans e') (timeShift θ a w) = _
    rw [h2, h3, adsCover_adsPolar_add, mul_smul, mul_smul, inv_smul_smul]

/-- **`e(Σ_θ)` is an open neighbourhood of every point `p = (t₀, c)` of the line of `𝒫_θ`**: `exists_particle_embedding` followed by a time translation. -/
theorem exists_particle_embedding_at {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = θ) (t₀ : ℝ) :
    ∃ j : Susp (BiSusp L) → ParticleSpace θ, (Δ.liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j ∧ (∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), j x = (t₀, apex)) ∧
      range j = {w | |w.1 - t₀| < Real.pi ∧ -1 < Real.cos (w.1 - t₀) / Real.cos (rad w.2)} ∧
      ∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), ∀ z, z ∈ offFutures Δ.liftedSusp x ↔ |(j z).1 - t₀| ≤ rad (j z).2 := by
  obtain ⟨j, h1, h2, h3, h4⟩ := exists_particle_embedding Δ hp hC
  refine ⟨timeShift θ t₀ ∘ j, (isIsometricEmbedding_timeShift t₀).comp h1, fun x hx => ?_, ?_, fun x hx z => ?_⟩
  · rw [Function.comp_apply, h2 x hx, timeShift_apply, zero_add]
  · rw [range_comp, h3]
    ext w
    constructor
    · rintro ⟨z, ⟨h5, h6⟩, rfl⟩
      rw [timeShift_apply]; simp only [mem_setOf_eq, add_sub_cancel_right]; exact ⟨h5, h6⟩
    · rintro ⟨h5, h6⟩
      exact ⟨(w.1 - t₀, w.2), ⟨h5, h6⟩, by rw [timeShift_apply]; exact Prod.ext (sub_add_cancel _ _) rfl⟩
  · rw [h4 x hx z, Function.comp_apply, timeShift_apply, add_sub_cancel_right]

/-- **Every point of the line of `𝒫_θ` is a singular-line point of record with link `𝔢(L)`**, for every circle `L` of cone angle `θ` over a point of `ℍ²₊`: `Σ_θ = 𝔢(L)` « is the link of a singular point of `𝒫_θ` » (l.2966–2967). -/
theorem isSingLinePointVia_particle {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = θ) {x : ParticleSpace θ}
    (hx : x ∈ (particleStructure θ).sing) : (particleStructure θ).IsSingLinePointVia x Δ := by
  obtain ⟨t₀, y⟩ := x
  obtain rfl : y = apex := hx.2
  obtain ⟨j, ⟨ψ, hψ, rfl, h1⟩, h2, -⟩ := exists_particle_embedding_at Δ hp hC t₀
  haveI := C.nonempty
  set x' : Susp (BiSusp L) := Δ.suspPt ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), 0)
  have hx' : x' ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  have h3 : x' ∈ ψ.source := hψ ▸ mem_univ _
  refine ⟨ψ.symm, h2 x' hx' ▸ ψ.map_source h3, ?_, h1.symm⟩
  rw [← h2 x' hx', ψ.left_inv h3]; exact hx'

/-- **`𝒫_θ` is a singular AdS spacetime of record** (`bbsdef:singular_ads_spacetime_manifold`), for every `θ > 0`. -/
theorem isSingularAdSSpacetime_particle : IsSingularAdSSpacetime (ParticleSpace θ) (particleStructure θ) := by
  obtain ⟨L, _, C, h1, h2, -⟩ := exists_elliptic_coneAngle (p := HS.pole 2) (minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus) hθ.out
  obtain ⟨Δ⟩ := C.nonempty_devData
  have key : ∀ x ∈ (particleStructure θ).sing, (particleStructure θ).IsSingLinePointVia x Δ := fun x hx => isSingLinePointVia_particle Δ (h1 ▸ HS.pole_mem_hypPlus) h2 hx
  refine ⟨⟨inferInstance, fun x => ?_⟩, fun x hx => ?_⟩
  · by_cases hx : x ∈ (particleStructure θ).sing
    · obtain ⟨φ, h3, -, -⟩ := key x hx
      obtain ⟨c, hc⟩ := (Δ.isSingularKSpacetime (-1)).1.exists_chart (φ x)
      exact ⟨φ.trans c, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨h3, hc⟩⟩
    · obtain ⟨_, ⟨φ₀, e, -, rfl⟩, h3⟩ := (particleStructure θ).exists_chart hx
      rw [OpenPartialHomeomorph.trans_source] at h3
      exact ⟨(particleChart θ φ₀).trans (AdSCover.toProd.trans realProdPlaneHomeo).toOpenPartialHomeomorph, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨h3.1, trivial⟩⟩
  · obtain ⟨φ, h3, -, h4⟩ := key x hx
    exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, φ, h3, h4⟩

/-- **It is a particle structure of record** (`GX.SingularChartStructure.IsParticleStructure`): one time-like singular line, no interaction. -/
theorem isParticleStructure_particle : (particleStructure θ).IsParticleStructure := fun x hx => by
  obtain ⟨L, _, C, h1, h2, -⟩ := exists_elliptic_coneAngle (p := HS.pole 2) (minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus) hθ.out
  obtain ⟨Δ⟩ := C.nonempty_devData
  exact ⟨L, inferInstance, C, Δ, isSingLinePointVia_particle Δ (h1 ▸ HS.pole_mem_hypPlus) h2 hx, h1 ▸ minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus⟩

omit hθ in
/-- `{|t − t₀| ≤ σ}` is the complement of the future and the past of `p = (t₀, c)`, for the static causality of `ℝ × H_θ`. -/
theorem static_offFutures [Fact (0 < θ)] (t₀ : ℝ) :
    {w : ParticleSpace θ | |w.1 - t₀| ≤ rad w.2} = ((Causal.staticCausality (SphHemiCone θ)).Iplus ⊤ {(t₀, apex)} ∪ (Causal.staticCausality (SphHemiCone θ)).Iminus ⊤ {(t₀, apex)})ᶜ := by
  ext w
  rw [mem_compl_iff, mem_union, Causal.staticCausality.mem_Iplus_top, Causal.staticCausality.mem_Iminus_top, dist_comm w.2]
  show _ ↔ ¬ (rad w.2 < w.1 - t₀ ∨ rad w.2 < t₀ - w.1)
  rw [mem_setOf_eq, abs_le, not_or, not_lt, not_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Spacetime

/-! ## 7. `bbslem:surgery_key` -/

section Main

open SphHemiCone

universe u

variable {S : Type u} [TopologicalSpace S] {A : SingularHSStructure S} {T Hm Hp Cm Cp : Set S} {f : GTilde} {θ : ℝ}

theorem isOpen_dsPart (hA : IsRegularSphere A) : IsOpen A.dsPart ∧ A.dsPart.Nonempty := by
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
  have H := (hA.annulus hP).1
  rw [(parts_of_picture hA hP).1]
  exact ⟨hA.surface.isOpen_of_mem_dsRegions H.region, by obtain ⟨p, hp, h⟩ := H.region; exact ⟨p, h ▸ mem_connectedComponentIn hp⟩⟩

theorem suspCone_dsPart_subset {B : LiftedSingularHSStructure S} {x : Susp S} (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) : suspCone B.toSingular.dsPart ⊆ offFutures B x := by
  rw [offFutures, B.compl_ownChron_vertex hB hx]
  rintro _ ⟨q, ⟨h6, h7⟩, rfl⟩
  exact Or.inr ⟨q, ⟨Or.inl h6, h7⟩, rfl⟩

/-- The embedding of `bbslem:surgery_key`, for one lifted structure and one point `p = (t₀, c)` of the line of `𝒫_θ`. -/
theorem exists_embedding_particle [Fact (0 < θ)] {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hP : Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp)
    (hf : HasHolonomy B.toSingular Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) (t₀ : ℝ) :
    ∃ Φ : offFutures B x → ParticleSpace θ, IsEmbeddingOn (B.kSuspStructure (-1)) (offFutures B x) (particleStructure θ) Φ ∧ (∀ z : offFutures B x, (z : Susp S) = x → Φ z = (t₀, apex)) ∧
      range Φ = {w | |w.1 - t₀| ≤ rad w.2} ∧
      ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), Θ.source = suspCone B.toSingular.dsPart ∧ (∀ z : offFutures B x, (z : Susp S) ∈ suspCone B.toSingular.dsPart → Θ z = Φ z) ∧
        (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ := by
  obtain ⟨-, -, ⟨L, _, C, ⟨Δ⟩, hp, hC⟩, -⟩ := iso_suspension hA hP hf he hθ
  haveI := C.nonempty
  set x' : Susp (BiSusp L) := Δ.suspPt ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), 0) with hx'
  have hx' : x' ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_embedding_susp hB hA hP hf he hθ hx Δ hp hC hx'
  obtain ⟨j, k1, k2, k3, k4⟩ := exists_particle_embedding_at Δ hp hC t₀
  have hjo := k1.isOpenEmbedding
  have h5 := h1.comp k1
  have hA' : IsRegularSphere Δ.liftedSusp.toSingular := by rw [Δ.toSingular_liftedSusp]; exact isRegularSphere_susp Δ hp
  have hB' := Δ.isLiftedSingularHSSurface
  obtain ⟨o1, n1⟩ := isOpen_dsPart hA
  obtain ⟨o2, -⟩ := isOpen_dsPart hA'
  obtain ⟨Θ, t1, -, t3, t4⟩ := h5.exists_isIso (U := suspCone B.toSingular.dsPart) (V := j '' suspCone Δ.liftedSusp.toSingular.dsPart) (isOpen_suspCone o1) (hjo.isOpenMap _ (isOpen_suspCone o2)) (suspCone_dsPart_subset hB hx)
    (by rw [range_comp]; exact image_mono (h3 ▸ suspCone_dsPart_subset hB' hx')) (fun z => by rw [Function.comp_apply, hjo.injective.mem_set_image]; exact h4 z)
    (by obtain ⟨σ, hσ⟩ := n1; exact ⟨_, (σ, 1), ⟨hσ, mem_Ioi.2 one_pos⟩, rfl⟩)
  refine ⟨j ∘ Φ, h5, fun z hz => by rw [Function.comp_apply, h2 z hz]; exact k2 _ hx', ?_, Θ, t1, t3, t4⟩
  rw [range_comp, h3]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (k4 _ hx' z).1 hz
  · intro hw
    have hπ := Real.pi_pos
    have hw : |w.1 - t₀| ≤ rad w.2 := hw
    have h6 := rad_lt w.2
    obtain ⟨z, rfl⟩ : w ∈ range j := by
      rw [k3]
      have h7 : 0 ≤ Real.cos (w.1 - t₀) := by
        rw [← Real.cos_abs]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (w.1 - t₀)], by linarith⟩
      have h8 : 0 < Real.cos (rad w.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg w.2], h6⟩
      exact ⟨by linarith, by linarith [div_nonneg h7 h8.le]⟩
    exact ⟨z, (k4 _ hx' z).2 hw, rfl⟩

/-- **The lemma** (l.2950–2957). `Σ = (S, A)` a causally regular HS-sphere containing only elliptic singularities (`IsRegularSphere`), `C₊ = Cp` the circle of photons bounding its future hyperbolic part, which carries an elliptic structure of angle `θ`: a lifted holonomy `f` is elliptic or central, of real angle `θ`.
Then `Σ` has lifted structures `B`, `θ > 0`, and for every `B`, `p₀ = x` the vertex of `e(Σ)` and every point `p = (t₀, c)` of the line of `𝒫_θ`: the set `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))` is `{p₀} ∪ e(closure T)`, `T` the de Sitter region, and there is an embedding `Φ` of this set in `𝒫_θ`, `p₀ ↦ p`, onto `{|t − t₀| ≤ σ}`:
a topological embedding, one element of `G₋₁` in the charts near every point but `p₀`, the light cone included (`IsEmbeddingOn`), and an isomorphism of record `Θ` between open sets on the open part `e(T)`. -/
theorem surgery_key (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) (hf : HasHolonomy A Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A → IsLiftedSingularHSSurface S B → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ t₀ : ℝ,
        offFutures B x = insert x (suspCone (closure T)) ∧
        ∃ Φ : offFutures B x → ParticleSpace θ, IsEmbeddingOn (B.kSuspStructure (-1)) (offFutures B x) (particleStructure θ) Φ ∧ (∀ z : offFutures B x, (z : Susp S) = x → Φ z = (t₀, apex)) ∧
          range Φ = {w | |w.1 - t₀| ≤ rad w.2} ∧
          ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), Θ.source = suspCone A.dsPart ∧ (∀ z : offFutures B x, (z : Susp S) ∈ suspCone A.dsPart → Θ z = Φ z) ∧
            (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ := by
  haveI := hA.surface.1.t2Space
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  obtain ⟨h0, -⟩ := iso_suspension hA hP hf he hθ
  refine ⟨hA.surface.exists_lifted, h0, ?_⟩
  haveI : Fact (0 < θ) := ⟨h0⟩
  rintro B rfl hB x hx t₀
  exact ⟨offFutures_eq hB hA hP hx, exists_embedding_particle hB hA hP hf he hθ hx t₀⟩

/-- In `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))` the only singular point is `p₀`: every other point has a chart, so that the clause `IsEmbeddingOn.reads` bears on it. -/
theorem mem_sing_iff_eq_vertex {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {z : Susp S} (hz : z ∈ offFutures B x) :
    z ∈ (B.kSuspStructure (-1)).sing ↔ z = x := by
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
  rw [offFutures_eq hB hA hP hx] at hz
  refine ⟨fun h => hz.resolve_right fun h1 => notMem_sing_of_mem_suspCone (-1) (hA.annulus hP).2.2.1 z h1 h, ?_⟩
  rintro rfl
  exact Or.inl hx

/-- **Instance**: for every `θ > 0` and every `p ∈ ℍ²₊` there is a circle `L` of cone angle `θ` over `p`, and `Σ = 𝔢(L)`, singular at its two poles, satisfies all the hypotheses of `surgery_key`, with `f = R̃(θ)`; its lifts of record are a `B` of the conclusion. -/
theorem instance_elliptic_circle {θ : ℝ} (hθ : 0 < θ) {p : HS 2} (hp : p ∈ HS.piece 2 .hypPlus) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.pt = p ∧ C.coneAngle = θ ∧ IsRegularSphere Δ.suspStructure ∧ Δ.suspStructure.sing = BiSusp.poles L ∧
      (∃ T Hm Hp Cm Cp, Thierry.RegularPicture Δ.suspStructure T Hm Hp Cm Cp ∧ HasHolonomy Δ.suspStructure Cp (GTilde.rot θ)) ∧ (GTilde.IsElliptic (GTilde.rot θ) ∨ GTilde.toPSL (GTilde.rot θ) = 1) ∧ GTilde.angle (GTilde.rot θ) = θ ∧
      Δ.liftedSusp.toSingular = Δ.suspStructure ∧ IsLiftedSingularHSSurface (BiSusp L) Δ.liftedSusp := by
  obtain ⟨L, _, i, _, C, _, Δ, _, h1, -, h2, -, h3, T, Hm, Hp, Cm, Cp, h4, h5, h6, h7, -⟩ := instance_elliptic hθ hp hp
  exact ⟨L, i, C, Δ, h1, h2, h3, rfl, ⟨T, Hm, Hp, Cm, Cp, h4, h5⟩, h6, h7, Δ.toSingular_liftedSusp, Δ.isLiftedSingularHSSurface⟩

end Main

end GX.SurgeryKey
