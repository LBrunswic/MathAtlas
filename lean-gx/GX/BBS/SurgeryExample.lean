import GX.BBS.SurgeryKey
import GX.BBS.BigBangFuture
import GX.BBS.HSHyphypTachyon
import GX.Lorentz.ExtensionGlue

/-!
# The surgery backwards (BBS § 7.2): off the cones of the interaction, an open part of a spacetime with one interaction is isometric to a spacetime without interaction off the cones of a particle

`bbsprop:example`, `papers/bbs/legacy/labeled/colI_v1.tex` l.3062–3071, proof l.3073–3089. Roadmap target `T-bbs-s7-example-surgery` (`papers/bbs/NOTES-3+1.md` N68 § 2; DEC-284, DEC-331, DEC-335). `l.` is a line of that file. The label is marked in `GX/BBS/SurgeryEvery.lean`, under DEC-353: `GX.SurgeryEvery.example_every` has the slab `S × ℝ` of the printed definition, for a small `M'`. The relation `IsSurgery` alone leaves the slab out (SCOPE (a)); this file has a large `M'`. 0 `sorry`, standard axioms only.

> Let $\hat M$ be a spacetime with conical singularities homeomorphic to $S\times\mathbb R$ containing only one interaction between particles. Suppose moreover that a neighborhood of the interaction point is isometric to an open subset in $e(\Sigma)$, where $\Sigma$ is a HS-surface as in Lemma~\ref{surgery-key}.
> Then a subset of $M$ is obtained by a surgery on a spacetime without interaction. (l.3064–3070)
>
> glue $M'\setminus ( I^+(p)\cup I^-(p))$ and $C_0$ by identifying $C\setminus (I^+(p)\cup I^-(p))$ to $C_0\cap e(D)$. […] We say that $\hat M$ is obtained by a surgery on $M'$. (l.3054–3059)

## Main declarations

`p₀` is the interaction, `φ` the isometry near it, `B` the lifts of `Σ`, `Φ` an embedding of the key lemma, `p = (t₀, c)`.

* **The theorem** `example_surgery`, for `M̂` as in `IsOneInteractionSpacetime` and `Σ` as in `IsKeySphere`. (1) For all open `C₀ ⊆ M'` with `p₀ ∈ C₀` in which the closed cones of `p₀` are closed (`ConesClosed`), `M'` is obtained, in the sense of `IsSurgery`, from a singular AdS spacetime of record, a particle structure, without interaction. (2) Such `M'` exist, containing everything outside a given neighbourhood of `p₀`. (3) The condition of (1) holds if the closed caps of `C₀` are in the frontier of `M'`, as l.3084–3085 has it for the open caps (SCOPE (c)).
* **The relation** `IsSurgery`, « obtained by a surgery » without the clauses of SCOPE (a): `M' ∖ (I⁺(p₀) ∪ I⁻(p₀))` is isometric to `M⁰ ∖ (I⁺(p) ∪ I⁻(p))`, light cones included (`IsEmbeddingOn`, DEC-335 (a)), and there `C₀` corresponds to `C` by `Φ`; `C` is isometric to an open part of `𝒫_θ`, `C₀` to one of `e(Σ)`; the closed cones are closed on both sides.
* **`Φ`** `IsKeyEmbedding`, `exists_keyEmbedding`: `GX.SurgeryKey.exists_embedding_particle`, with one more clause, the light cone goes to the light cone.
* **The gluing** `exists_surgery`: `M⁰` is `M'` less the closed cones, glued with `C`; Hausdorff by `graph_closed`.
* **Which `M'`** `exists_place`, `isClosed_cones_iff`, `conesClosed_of_caps`, `conesClosed_of_printed_caps`. **Which `C`** `exists_open_piece`.
* **Instance** `instance_three_lines`.

## The relation, tested

* It gives an isomorphism of record off the closed cones: `IsSurgery.exists_isIso`; `Ψ p₀ = p` (`IsSurgery.map_vertex`), a point of a singular line (`IsSurgery.mem_sing`).
* If `M⁰` has no interaction, `p₀` is the only possible interaction of `M'`: `IsSurgery.eq_of_isInteraction`. A spacetime with a second interaction is not obtained in this way.
* `M⁰`, `C`, `Φ` and the open part `φ(C₀)` of `e(Σ)` determine `M'` up to isometry: `IsSurgery.unique`. The closedness of the cones is used there.
* `M' = C₀` is allowed, and then says little; this is why (2) is part of the statement.

## Hypothesis checklist

| BBS | here |
|---|---|
| « a spacetime with conical singularities » (l.3064) | ✓ `IsSingularAdSSpacetime`, Hausdorff |
| « homeomorphic to `S × ℝ` » (l.3064–3065) | ⚠ weakened: not asked, not used |
| « only one interaction between particles » (l.3065–3066) | ✓ `IsOneInteractionSpacetime`: `p₀` is an interaction, every other singular point is on a time-like singular line, any cone angle; other lines are allowed |
| « a neighborhood […] isometric to an open subset in `e(Σ)` » (l.3066–3068) | ✓ `φ`, `IsIso`; that `φ p₀` is the vertex is proved |
| « as in Lemma surgery-key » (l.3068–3069) | ✓ `IsKeySphere`, the hypotheses of `GX.SurgeryKey.surgery_key` |
| « a subset of `M` » (l.3069) | ⚠ `M` is read `M̂`; the subset is an open `M' ∋ p₀`: every one with `ConesClosed` |
| « is obtained by a surgery » (l.3069–3070) | ⚠ less than l.3019–3029 and l.3053–3059: `IsSurgery`, SCOPE (a) |
| « a spacetime without interaction » (l.3070) | ✓ `IsSingularAdSSpacetime`, `IsParticleStructure`, no `IsInteraction` |

## SCOPE (disclosed)

* **(a) The slab is missing.** In l.3053–3059 `M'` is an open deformation retract with space-like boundary, the result is homeomorphic to a surface `× ℝ` as `M` is (l.3043–3044), and `C`, `C₀` are cylindrical (l.3019–3029). None of this is in the conclusion, not even if a space-like slice through `p₀` exists: `C₀` and `C` are open sets, not balls, and `M'` and `M⁰` are not said to be `S × ℝ`, nor connected. With `C₀` cylindrical in `e(Σ)` and `C` in `𝒫_θ`: `GX.SurgeryCylindrical.example_surgery_cylindrical_both`. By hand, the `M'` of `exists_place` is not a surface `× ℝ` if `M̂` is one: it has two more ends. `C` is any open set that corresponds to `C₀`; outside the image of `Φ` it is free, so `M⁰` may contain the whole of `I^±(p)`.
* **(b) `I^±(p₀)`, `I^±(p)`** are those of `e(Σ)` (DEC-331 (a)) and of the static causality of `𝒫_θ` (`GX.SurgeryKey.static_offFutures`), read in `C₀` and in `C`. That they are the futures and pasts in `M'` and `M⁰` for the curves of record is not stated.
* **(c) (3)** has the closed caps, light cone included, in the frontier of `M'`; that a retract as in l.3053–3054 exists is not claimed. With the open caps `∂C₀ ∩ I^±(p₀)` of l.3024: `conesClosed_of_printed_caps`, if they are dense in the closed ones. `exists_place` gives both.
* **(d) `M⁰` may have other singular lines**, those of `M'` that are not in the cones; l.3087 says « only one singular line ».
* **(e) At `p₀`**, which has no chart, the isometry is continuity in both directions, and singular to singular.
* **(f) The instance**: two of its three lines have the cone angle `θ`, any `θ > 0`; the third is a point of cone angle `2π` declared singular (DEC-252 (d)). With the double of a triangle of l.2844–2848, three genuine particles, `0 < θ < 2π`: `GX.HSTri.instance_slice_triangle` (GX/Lorentz/HSTriangle.lean).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. `graph_closed` starts from a source compiled in N68.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective

namespace GX.SurgeryExample

universe u v

/-! ## 1. The embedding of the key lemma, with its two open parts -/

section Key

variable {S : Type v} [TopologicalSpace S] {θ : ℝ} [hθ0 : Fact (0 < θ)]

/-- The closed cones of the vertex of `e(Σ)`: the vertex, and the rays over the points of `Σ` which are not in its de Sitter part, the light cone included. -/
def closedCones (B : LiftedSingularHSStructure S) : Set (Susp S) := (suspCone B.toSingular.dsPart)ᶜ

/-- `I⁺(p) ∪ I⁻(p)` in `𝒫_θ`, `p = (t₀, c)` (`GX.SurgeryKey.static_offFutures`). -/
def particleCones (θ t₀ : ℝ) : Set (ParticleSpace θ) := {w | rad w.2 < |w.1 - t₀|}

/-- The closed cones of `p = (t₀, c)` in `𝒫_θ`: `p` and its light cone are in it. -/
def closedParticleCones (θ t₀ : ℝ) : Set (ParticleSpace θ) := {w | rad w.2 ≤ |w.1 - t₀|}

/-- **`Φ` is an embedding as in `bbslem:surgery_key`**: an embedding (`IsEmbeddingOn`, DEC-335 (a)) of `e(Σ) ∖ (I⁺(x) ∪ I⁻(x))` in `𝒫_θ`, which sends the vertex `x` to `p = (t₀, c)`, is onto `𝒫_θ ∖ (I⁺(p) ∪ I⁻(p))`, and matches the complements of the closed cones. -/
structure IsKeyEmbedding (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (Φ : offFutures B x → ParticleSpace θ) : Prop where
  emb : IsEmbeddingOn (B.kSuspStructure (-1)) (offFutures B x) (particleStructure θ) Φ
  vertex : ∀ z : offFutures B x, (z : Susp S) = x → Φ z = (t₀, apex)
  range : range Φ = (particleCones θ t₀)ᶜ
  cone : ∀ z : offFutures B x, Φ z ∈ closedParticleCones θ t₀ ↔ (z : Susp S) ∈ closedCones B

theorem continuous_radSub (θ t₀ : ℝ) : Continuous fun w : ParticleSpace θ => |w.1 - t₀| - rad w.2 :=
  (continuous_abs.comp (continuous_fst.sub continuous_const)).sub (continuous_rad.comp continuous_snd)

theorem isOpen_particleCones (θ t₀ : ℝ) : IsOpen (particleCones θ t₀) := by
  have : particleCones θ t₀ = {w | 0 < |w.1 - t₀| - rad w.2} := by ext w; show rad w.2 < |w.1 - t₀| ↔ 0 < |w.1 - t₀| - rad w.2; exact sub_pos.symm
  rw [this]; exact isOpen_lt continuous_const (continuous_radSub θ t₀)

theorem isClosed_closedParticleCones (θ t₀ : ℝ) : IsClosed (closedParticleCones θ t₀) := by
  have : closedParticleCones θ t₀ = {w | 0 ≤ |w.1 - t₀| - rad w.2} := by ext w; show rad w.2 ≤ |w.1 - t₀| ↔ 0 ≤ |w.1 - t₀| - rad w.2; exact sub_nonneg.symm
  rw [this]; exact isClosed_le continuous_const (continuous_radSub θ t₀)

theorem particleCones_subset (θ t₀ : ℝ) : particleCones θ t₀ ⊆ closedParticleCones θ t₀ := fun w (h : rad w.2 < |w.1 - t₀|) => show rad w.2 ≤ |w.1 - t₀| from h.le

omit hθ0 in
/-- A point of the light cone, or `p` itself, is a limit of points of `I⁺(p) ∪ I⁻(p)`. -/
theorem notMem_closedParticleCones_of_mem_nhds {t₀ : ℝ} {w : ParticleSpace θ} (h : (particleCones θ t₀)ᶜ ∈ 𝓝 w) : w ∉ closedParticleCones θ t₀ := by
  intro hw
  have hle : rad w.2 ≤ |w.1 - t₀| := hw
  have key : ∀ s : ℝ, (∀ δ : ℝ, 0 < δ → |w.1 - t₀| < |w.1 + s * δ - t₀|) → False := fun s hs => by
    have hc : Tendsto (fun δ : ℝ => ((w.1 + s * δ, w.2) : ParticleSpace θ)) (𝓝[>] 0) (𝓝 w) := by
      have : Continuous fun δ : ℝ => ((w.1 + s * δ, w.2) : ParticleSpace θ) := by fun_prop
      have h0 := this.tendsto 0
      simp only [mul_zero, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((hc.eventually h).and self_mem_nhdsWithin).exists
    exact h1 (lt_of_le_of_lt hle (hs δ h2))
  rcases le_total t₀ w.1 with h0 | h0
  · refine key 1 fun δ hδ => ?_
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · refine key (-1) fun δ hδ => ?_
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

variable {B : LiftedSingularHSStructure S} {x : Susp S} {t₀ : ℝ}

theorem mem_closedCones_of_eq_vertex (hx : x ∈ (Susp.O : Set (Susp S))) : x ∈ closedCones B := fun h =>
  (Susp.notMem_O_iff.2 (LiftedSingularHSStructure.mem_suspCone_iff.1 h).1) hx

/-- `I⁺(x) ∪ I⁻(x)` is in the closed cones. -/
theorem compl_offFutures_subset (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) : (offFutures B x)ᶜ ⊆ closedCones B :=
  compl_subset_compl.2 (suspCone_dsPart_subset hB hx)

theorem vertex_mem_offFutures (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) : x ∈ offFutures B x := by
  rw [offFutures, B.compl_ownChron_vertex hB hx]; exact mem_insert _ _

/-- A point of the complement of `I⁺(x) ∪ I⁻(x)` which is interior to it is off the light cone. -/
theorem mem_suspCone_of_mem_nhds (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) {z : Susp S} (hzx : z ≠ x) (h : offFutures B x ∈ 𝓝 z) :
    z ∈ suspCone B.toSingular.dsPart := by
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
  have hz := mem_of_mem_nhds h
  rw [offFutures_eq hB hA hP hx] at hz h
  have h1 := hz.resolve_left hzx
  obtain ⟨h2, h3⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 h1
  rw [(parts_of_picture hA hP).1, LiftedSingularHSStructure.mem_suspCone_iff]
  refine ⟨h2, ?_⟩
  have hd : closure T ∈ 𝓝 z.dir := by
    have hc : ContinuousAt (fun σ : S => Susp.mk (σ, z.r)) z.dir := (Susp.continuous_mk_left z.r).continuousAt
    have h4 : ∀ᶠ σ in 𝓝 z.dir, Susp.mk (σ, z.r) ∈ insert x (suspCone (closure T)) :=
      hc.eventually (by show _ ∈ 𝓝 (Susp.mk (z.dir, z.r)); rw [Susp.mk_dir_r]; exact h)
    filter_upwards [h4] with σ hσ
    rcases hσ with hσ | hσ
    · exact absurd (hσ ▸ hx : Susp.mk (σ, z.r) ∈ (Susp.O : Set (Susp S))) (Susp.notMem_O_iff.2 h2)
    · have := (LiftedSingularHSStructure.mem_suspCone_iff.1 hσ).2
      rwa [Susp.dir_mk_of_pos h2] at this
  have hopen : ∀ {H : Set S}, IsOpen H → Disjoint H T → z.dir ∉ frontier H := fun {H} _ hd' hf => by
    obtain ⟨σ, h5, h6⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hf) _ (interior_mem_nhds.2 hd)
    obtain ⟨σ', h7, h8⟩ := mem_closure_iff.1 (interior_subset h5) _ (‹IsOpen H›) h6
    exact disjoint_left.1 hd' h7 h8
  have hTd : ∀ b, ∀ H ∈ B.toSingular.hypRegions b, IsOpen H ∧ Disjoint H T := fun b H hH => by
    obtain ⟨p, hp, rfl⟩ := id hH
    refine ⟨hA.surface.isOpen_of_mem_hypRegions hH, disjoint_left.2 fun σ h5 h6 => ?_⟩
    have h7 := connectedComponentIn_subset _ _ h5
    rw [← (parts_of_picture hA hP).1] at h6
    exact Set.disjoint_left.1 (B.toSingular.disjoint_hypPart_dsPart b) h7 h6
  have h4 := (hA.annulus hP).2.2.2
  rw [← h4] at h3
  rcases h3 with (h3 | h3) | h3
  · exact h3
  · obtain ⟨h5, h6⟩ := hTd false Hm (by rw [hP.past]; rfl)
    exact absurd (hP.frontier_past ▸ h3) (hopen h5 h6)
  · obtain ⟨h5, h6⟩ := hTd true Hp (by rw [hP.future]; rfl)
    exact absurd (hP.frontier_future ▸ h3) (hopen h5 h6)

/-- **An embedding as in the key lemma exists**, for every `t₀`. -/
theorem exists_keyEmbedding {T Hm Hp Cm Cp : Set S} {f : GTilde} (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hP : Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp)
    (hf : HasHolonomy B.toSingular Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) (hx : x ∈ (Susp.O : Set (Susp S))) (t₀ : ℝ) :
    ∃ Φ : offFutures B x → ParticleSpace θ, IsKeyEmbedding B x t₀ Φ := by
  obtain ⟨Φ, h1, h2, h3, Θ, h4, h5, h6⟩ := exists_embedding_particle hB hA hP hf he hθ hx t₀
  have h3' : range Φ = (particleCones θ t₀)ᶜ := by rw [h3]; ext w; show |w.1 - t₀| ≤ rad w.2 ↔ ¬ rad w.2 < |w.1 - t₀|; exact not_lt.symm
  refine ⟨Φ, h1, h2, h3', fun z => not_iff_not.1 ?_⟩
  rw [closedCones, mem_compl_iff, not_not]
  constructor
  · intro hz
    by_cases hzx : (z : Susp S) = x
    · exact absurd (show Φ z ∈ closedParticleCones θ t₀ by
        rw [h2 z hzx]; show rad (apex : SphHemiCone θ) ≤ _; rw [show rad (apex : SphHemiCone θ) = 0 from dist_self _]; exact abs_nonneg _) hz
    refine mem_suspCone_of_mem_nhds hB hA hx hzx ?_
    -- near `z` the map is one element of `G` in charts, and its image is a neighbourhood
    have hzs : (z : Susp S) ∉ (B.kSuspStructure (-1)).sing := fun h => hzx ((mem_sing_iff_eq_vertex hB hA hx z.2).1 h)
    obtain ⟨e, he, hze⟩ := (B.kSuspStructure (-1)).exists_chart hzs
    obtain ⟨e', he', hze'⟩ := (particleStructure θ).exists_chart (fun h => hzs ((h1.sing z).1 h))
    obtain ⟨g, hg⟩ := h1.reads z e he hze e' he' hze'
    have hN : range Φ ∈ 𝓝 (Φ z) := by
      rw [h3']
      exact mem_of_superset ((isClosed_closedParticleCones θ t₀).isOpen_compl.mem_nhds hz) (compl_subset_compl.2 (particleCones_subset θ t₀))
    have k1 : Filter.map Φ (𝓝 z) = 𝓝 (Φ z) := h1.embedding.map_nhds_of_mem z hN
    have k2 : Filter.map (fun y : offFutures B x => g • e y) (𝓝 z) = 𝓝 (g • e z) := by
      rw [← hg.self_of_nhds, ← e'.map_nhds_eq hze', ← k1, Filter.map_map]
      exact (Filter.map_congr hg).symm
    have k3 : Filter.map (fun y : offFutures B x => e y) (𝓝 z) = 𝓝 (e z) := by
      have := congrArg (Filter.map fun w => g⁻¹ • w) k2
      rw [Filter.map_map, show (𝓝 (g • e z)) = Filter.map (fun w => g • w) (𝓝 (e z)) from ((Homeomorph.smul g).map_nhds_eq _).symm, Filter.map_map] at this
      simpa [Function.comp_def, inv_smul_smul] using this
    have k4 : Filter.map (Subtype.val : offFutures B x → Susp S) (𝓝 z) = 𝓝 (z : Susp S) := by
      have h7 : Filter.map e.symm (𝓝 (e z)) = 𝓝 (z : Susp S) := by
        have := e.symm.map_nhds_eq (e.map_source hze); rwa [e.left_inv hze] at this
      rw [← h7, ← k3, Filter.map_map]
      refine Filter.map_congr ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hze)] with y hy
      exact (e.left_inv hy).symm
    rw [← k4]
    exact Filter.mem_map.2 (Filter.univ_mem' fun y => y.2)
  · intro hz
    refine notMem_closedParticleCones_of_mem_nhds ?_
    rw [← h3', ← h5 z hz]
    have h7 : (z : Susp S) ∈ Θ.source := h4 ▸ hz
    refine mem_of_superset (Θ.open_target.mem_nhds (Θ.map_source h7)) fun w hw => ?_
    have h8 := Θ.map_target hw
    rw [h4] at h8
    exact ⟨⟨_, suspCone_dsPart_subset hB hx h8⟩, by rw [← h5 _ h8]; exact Θ.right_inv hw⟩

/-- **« Isometric »**: off the closed cones the embedding is an isomorphism of record between open sets. -/
theorem IsKeyEmbedding.exists_isIso {Φ : offFutures B x → ParticleSpace θ} (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsKeyEmbedding B x t₀ Φ) :
    ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), Θ.source = suspCone B.toSingular.dsPart ∧ Θ.target = (closedParticleCones θ t₀)ᶜ ∧
      (∀ z : offFutures B x, (z : Susp S) ∈ suspCone B.toSingular.dsPart → Θ z = Φ z) ∧ (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ := by
  obtain ⟨o1, σ, hσ⟩ := isOpen_dsPart hA
  exact h.emb.exists_isIso (SurgeryKey.isOpen_suspCone o1) (isClosed_closedParticleCones θ t₀).isOpen_compl (suspCone_dsPart_subset hB hx)
    (by rw [h.range]; exact compl_subset_compl.2 (particleCones_subset θ t₀))
    (fun z => by rw [mem_compl_iff, h.cone, closedCones, notMem_compl_iff]) ⟨_, (σ, 1), ⟨hσ, mem_Ioi.2 one_pos⟩, rfl⟩

end Key

/-! ## 2. « Obtained by a surgery » -/

section Surgery

variable {S : Type v} [TopologicalSpace S] {θ : ℝ} [hθ0 : Fact (0 < θ)] {N M' : Type*} [TopologicalSpace N] [TopologicalSpace M']

/-- `M' ∖ (I⁺(p₀) ∪ I⁻(p₀))`, the future and the past of `p₀ = φ⁻¹(x)` being those of `e(Σ)`, read in the neighbourhood `C₀ = φ.source` of `p₀` only. -/
def offCones (B : LiftedSingularHSStructure S) (x : Susp S) (φ : OpenPartialHomeomorph M' (Susp S)) : Set M' := (φ.source ∩ φ ⁻¹' (offFutures B x)ᶜ)ᶜ

/-- **`(M', A')` is obtained from `(N, A₀)` by the surgery that replaces `C` by `C₀`** (l.3053–3059, l.3086–3088), without the slab of the text: nothing here says that `M'` or `N` is `S × ℝ`, nor that `C` and `C₀` are cylindrical. `C = ψ.source` is a neighbourhood of a point `p` of a singular line, isometric by `ψ` to an open subset of `𝒫_θ`, `ψ p = (t₀, c)`; `C₀ = φ.source` is a neighbourhood of `p₀`, isometric by `φ` to an open subset of
`e(Σ)`, `φ p₀ = x` the vertex; `Φ` is an embedding as in the key lemma; the closed cones of `p` in `C`, of `p₀` in `C₀`, are closed; `Ψ` is an isometry of `M' ∖ (I⁺(p₀) ∪ I⁻(p₀))` onto `N ∖ (I⁺(p) ∪ I⁻(p))`, light cones included, under which `C₀` corresponds to `C`, by `Φ`. -/
structure IsSurgery (A₀ : SingularKStructure (-1) N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (A' : SingularKStructure (-1) M') (φ : OpenPartialHomeomorph M' (Susp S))
    (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (Φ : offFutures B x → ParticleSpace θ) (Ψ : offCones B x φ → N) : Prop where
  key : IsKeyEmbedding B x t₀ Φ
  iso : A₀.IsIso (particleStructure θ) ψ
  mem : (t₀, apex) ∈ ψ.target
  iso' : A'.IsIso (B.kSuspStructure (-1)) φ
  mem' : x ∈ φ.target
  closed : IsClosed (ψ.source ∩ ψ ⁻¹' closedParticleCones θ t₀)
  closed' : IsClosed (φ.source ∩ φ ⁻¹' closedCones B)
  emb : IsEmbeddingOn A' (offCones B x φ) A₀ Ψ
  range : range Ψ = (ψ.source ∩ ψ ⁻¹' particleCones θ t₀)ᶜ
  source_iff : ∀ y, Ψ y ∈ ψ.source ↔ (y : M') ∈ φ.source
  reads : ∀ y : offCones B x φ, (y : M') ∈ φ.source → ∃ h : φ y ∈ offFutures B x, ψ (Ψ y) = Φ ⟨φ y, h⟩

variable {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {A' : SingularKStructure (-1) M'} {φ : OpenPartialHomeomorph M' (Susp S)}
  {B : LiftedSingularHSStructure S} {x : Susp S} {t₀ : ℝ} {Φ : offFutures B x → ParticleSpace θ}

omit hθ0 in
theorem mem_offFutures_of_mem {y : M'} (h : y ∈ offCones B x φ) (hy : y ∈ φ.source) : φ y ∈ offFutures B x := by
  by_contra h1; exact h ⟨hy, h1⟩

/-- **The relation from its open part**: an isomorphism `Ξ` of `M'` less the closed cones of `p₀` onto `N` less the closed cones of `p` which on `C₀` is read by `Φ`, and `φ(C₀)` matched with `ψ(C)` by `Φ`, extend to the light cones. -/
theorem exists_isSurgery (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) (key : IsKeyEmbedding B x t₀ Φ) (iso : A₀.IsIso (particleStructure θ) ψ) (iso' : A'.IsIso (B.kSuspStructure (-1)) φ) (mem' : x ∈ φ.target)
    (himg : ∀ z : offFutures B x, Φ z ∈ ψ.target ↔ (z : Susp S) ∈ φ.target) {Ξ : OpenPartialHomeomorph M' N} (hΞ : A'.IsIso A₀ Ξ)
    (hs : Ξ.source = (φ.source ∩ φ ⁻¹' closedCones B)ᶜ) (ht' : Ξ.target = (ψ.source ∩ ψ ⁻¹' closedParticleCones θ t₀)ᶜ)
    (hc : ∀ y ∈ φ.source, y ∈ Ξ.source → ∀ h : φ y ∈ offFutures B x, Ξ y ∈ ψ.source ∧ ψ (Ξ y) = Φ ⟨φ y, h⟩) (hback : ∀ y ∈ Ξ.source, Ξ y ∈ ψ.source → y ∈ φ.source) :
    ∃ Ψ : offCones B x φ → N, IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ ∧ ∀ y : offCones B x φ, (y : M') ∈ Ξ.source → Ψ y = Ξ y := by
  classical
  let Ψ : offCones B x φ → N := fun y => if h : (y : M') ∈ φ.source then ψ.symm (Φ ⟨φ y, mem_offFutures_of_mem y.2 h⟩) else Ξ y
  have F1 : ∀ (y : offCones B x φ) (h : (y : M') ∈ φ.source), Φ ⟨φ y, mem_offFutures_of_mem y.2 h⟩ ∈ ψ.target ∧ Ψ y = ψ.symm (Φ ⟨φ y, mem_offFutures_of_mem y.2 h⟩) := fun y h =>
    ⟨(himg _).2 (φ.map_source h), dif_pos h⟩
  have F2 : ∀ y : offCones B x φ, (y : M') ∈ Ξ.source → Ψ y = Ξ y := fun y h => by
    by_cases hy : (y : M') ∈ φ.source
    · obtain ⟨h1, h2⟩ := hc y hy h (mem_offFutures_of_mem y.2 hy)
      rw [(F1 y hy).2, ← h2, ψ.left_inv h1]
    · exact dif_neg hy
  have F3 : ∀ y : M', y ∉ φ.source → y ∈ Ξ.source := fun y hy => by rw [hs]; exact fun h => hy h.1
  have F4 : ∀ y : offCones B x φ, Ψ y ∈ ψ.source ↔ (y : M') ∈ φ.source := fun y => by
    refine ⟨fun h => ?_, fun h => by rw [(F1 y h).2]; exact ψ.map_target (F1 y h).1⟩
    by_contra hy
    have h1 := F3 y hy
    rw [F2 y h1] at h
    exact hy (hback y h1 h)
  have F5 : ∀ (y : offCones B x φ) (h : (y : M') ∈ φ.source), ψ (Ψ y) = Φ ⟨φ y, mem_offFutures_of_mem y.2 h⟩ := fun y h => by
    rw [(F1 y h).2, ψ.right_inv (F1 y h).1]
  have F6 : ∀ y, y ∈ Ξ.source → y ∈ offCones B x φ := fun y hy h => by
    rw [hs] at hy; exact hy ⟨h.1, compl_offFutures_subset hB hx h.2⟩
  have hrange : range Ψ = (ψ.source ∩ ψ ⁻¹' particleCones θ t₀)ᶜ := by
    have hΦ : ∀ w, w ∉ particleCones θ t₀ ↔ w ∈ range Φ := fun w => by rw [key.range]; rfl
    ext z
    constructor
    · rintro ⟨y, rfl⟩ ⟨h1, h2⟩
      have h3 := (F4 y).1 h1
      rw [mem_preimage, F5 y h3] at h2
      exact (hΦ _).2 (mem_range_self _) h2
    · intro hz
      by_cases h1 : z ∈ ψ.source
      · obtain ⟨k, hk⟩ := (hΦ (ψ z)).1 fun h => hz ⟨h1, h⟩
        have hkt : (k : Susp S) ∈ φ.target := (himg k).1 (hk ▸ ψ.map_source h1)
        have h2 : φ.symm k ∈ φ.source := φ.map_target hkt
        have h3 : φ.symm k ∈ offCones B x φ := fun h => h.2 (by rw [φ.right_inv hkt]; exact k.2)
        refine ⟨⟨_, h3⟩, ?_⟩
        rw [(F1 ⟨_, h3⟩ h2).2, show (⟨φ (φ.symm k), mem_offFutures_of_mem h3 h2⟩ : offFutures B x) = k from Subtype.ext (φ.right_inv hkt), hk, ψ.left_inv h1]
      · have h2 : z ∈ Ξ.target := by rw [ht']; exact fun h => h1 h.1
        have h3 := Ξ.map_target h2
        exact ⟨⟨_, F6 _ h3⟩, by rw [F2 ⟨_, F6 _ h3⟩ h3]; exact Ξ.right_inv h2⟩
  have hinj : Function.Injective Ψ := fun y y' h => by
    by_cases hy : (y : M') ∈ φ.source
    · have hy' : (y' : M') ∈ φ.source := (F4 y').1 (h ▸ (F4 y).2 hy)
      have h1 := (F5 y hy).symm.trans ((congrArg ψ h).trans (F5 y' hy'))
      exact Subtype.ext (φ.injOn hy hy' (congrArg Subtype.val (key.emb.embedding.injective h1)))
    · have hy' : (y' : M') ∉ φ.source := fun h' => hy ((F4 y).1 (h ▸ (F4 y').2 h'))
      rw [F2 y (F3 y hy), F2 y' (F3 y' hy')] at h
      exact Subtype.ext (Ξ.injOn (F3 y hy) (F3 y' hy') h)
  have hev : ∀ y : offCones B x φ, (y : M') ∈ Ξ.source → ∀ᶠ y' in 𝓝 y, Ψ y' = Ξ y' := fun y hy =>
    Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (Ξ.open_source.mem_nhds hy)) fun y' hy' => F2 y' hy'
  have hind : IsInducing Ψ := by
    refine isInducing_iff_nhds.2 fun y => ?_
    by_cases hy : (y : M') ∈ φ.source
    · have hG : {y' : offCones B x φ | (y' : M') ∈ φ.source} ∈ 𝓝 y := continuous_subtype_val.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hy)
      set k : offFutures B x := ⟨φ y, mem_offFutures_of_mem y.2 hy⟩ with hk
      have hkn := key.emb.embedding.nhds_eq_comap k
      ext s
      constructor
      · intro hs'
        rw [nhds_subtype_eq_comap, φ.nhds_eq_comap_inf_principal hy] at hs'
        obtain ⟨s₁, h1, h2⟩ := mem_comap.1 hs'
        obtain ⟨t, ht, h1⟩ := mem_comap.1 (mem_inf_principal.1 h1)
        have h3 : (Subtype.val : offFutures B x → Susp S) ⁻¹' t ∈ 𝓝 k := continuous_subtype_val.continuousAt.preimage_mem_nhds ht
        rw [hkn] at h3
        obtain ⟨t', ht', h4⟩ := mem_comap.1 h3
        rw [← F5 y hy] at ht'
        refine mem_comap.2 ⟨ψ.source ∩ ψ ⁻¹' t', inter_mem (ψ.open_source.mem_nhds ((F4 y).2 hy)) (ψ.continuousAt ((F4 y).2 hy) ht'), fun y' hy' => h2 ?_⟩
        have hy2 := (F4 y').1 hy'.1
        have h5 : Φ ⟨φ y', mem_offFutures_of_mem y'.2 hy2⟩ ∈ t' := by rw [← F5 y' hy2]; exact hy'.2
        exact h1 (h4 h5) hy2
      · intro hs'
        rw [ψ.nhds_eq_comap_inf_principal ((F4 y).2 hy), F5 y hy] at hs'
        obtain ⟨s₁, h1, h2⟩ := mem_comap.1 hs'
        obtain ⟨t, ht, h1⟩ := mem_comap.1 (mem_inf_principal.1 h1)
        have h3 : Φ ⁻¹' t ∈ 𝓝 k := key.emb.embedding.continuous.continuousAt ht
        rw [nhds_subtype_eq_comap] at h3
        obtain ⟨t', ht', h4⟩ := mem_comap.1 h3
        refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem (φ.open_source.mem_nhds hy) (φ.continuousAt hy ht'))) fun y' hy' => h2 ?_
        refine h1 ?_ ((F4 y').2 hy'.1)
        rw [mem_preimage, F5 y' hy'.1]
        exact h4 hy'.2
    · have hyΞ := F3 y hy
      rw [F2 y hyΞ]
      have h0 : Ξ y ∉ ψ.source := fun h => hy (hback y hyΞ h)
      ext s
      constructor
      · intro hs'
        rw [nhds_subtype_eq_comap] at hs'
        obtain ⟨t, ht, h1⟩ := mem_comap.1 hs'
        have h2 : Ξ.symm ⁻¹' t ∩ Ξ.target ∈ 𝓝 (Ξ y) := inter_mem (Ξ.continuousAt_symm (Ξ.map_source hyΞ) (by rwa [Ξ.left_inv hyΞ])) (Ξ.open_target.mem_nhds (Ξ.map_source hyΞ))
        refine mem_comap.2 ⟨_, h2, fun y' hy' => h1 ?_⟩
        have h3 : (y' : M') ∈ Ξ.source := by
          rw [hs]
          rintro ⟨h4, h5⟩
          have h6 := hy'.2
          rw [ht'] at h6
          exact h6 ⟨(F4 y').2 h4, by rw [mem_preimage, F5 y' h4, key.cone]; exact h5⟩
        have h4 := hy'.1
        rw [mem_preimage, F2 y' h3, Ξ.left_inv h3] at h4
        exact h4
      · intro hs'
        obtain ⟨t, ht, h1⟩ := mem_comap.1 hs'
        have h2 : ∀ᶠ y' : offCones B x φ in 𝓝 y, Ξ (y' : M') ∈ t :=
          continuous_subtype_val.continuousAt.eventually (show ∀ᶠ z in 𝓝 (y : M'), Ξ z ∈ t from Ξ.continuousAt hyΞ ht)
        filter_upwards [h2, hev y hyΞ] with y' h3 h4
        exact h1 (by rw [mem_preimage, h4]; exact h3)
  refine ⟨Ψ, ⟨key, iso, ?_, iso', mem', ?_, ?_, ⟨⟨hind, hinj⟩, fun y => ?_, fun y e he hye e' he' hye' => ?_⟩, hrange, F4, fun y hy => ⟨mem_offFutures_of_mem y.2 hy, F5 y hy⟩⟩, F2⟩
  · have h1 : x ∈ offFutures B x := vertex_mem_offFutures hB hx
    have := (himg ⟨x, h1⟩).2 mem'
    rwa [key.vertex ⟨x, h1⟩ rfl] at this
  · have := Ξ.open_target; rw [ht'] at this; exact isOpen_compl_iff.1 this
  · have := Ξ.open_source; rw [hs] at this; exact isOpen_compl_iff.1 this
  · by_cases hy : (y : M') ∈ φ.source
    · rw [← iso.1 _ ((F4 y).2 hy), F5 y hy, key.emb.sing, iso'.1 _ hy]
    · rw [F2 y (F3 y hy)]; exact hΞ.1 _ (F3 y hy)
  · have hyr : (y : M') ∉ A'.sing := SurgeryKey.notMem_sing_of_mem_source he hye
    by_cases hy : (y : M') ∈ φ.source
    · set k : offFutures B x := ⟨φ y, mem_offFutures_of_mem y.2 hy⟩ with hk
      have hkr : φ y ∉ (B.kSuspStructure (-1)).sing := fun h => hyr ((iso'.1 _ hy).1 h)
      obtain ⟨c, hc1, hc2⟩ := (B.kSuspStructure (-1)).exists_chart hkr
      obtain ⟨c', hc1', hc2'⟩ := (particleStructure θ).exists_chart (fun h => hkr ((key.emb.sing k).1 h))
      have hcΨ : ContinuousAt Ψ y := hind.continuous.continuousAt
      have hyψ := (F4 y).2 hy
      have hΨr : Ψ y ∉ A₀.sing := SurgeryKey.notMem_sing_of_mem_source he' hye'
      obtain ⟨g₁, hg₁⟩ := iso'.2 _ hy hyr e he hye c hc1 hc2
      obtain ⟨g₂, hg₂⟩ := key.emb.reads k c hc1 hc2 c' hc1' hc2'
      obtain ⟨g₃, hg₃⟩ := iso.2 _ hyψ hΨr e' he' hye' c' hc1' (by rw [F5 y hy]; exact hc2')
      refine ⟨g₃⁻¹ * (g₂ * g₁), ?_⟩
      rw [nhds_subtype_eq_comap, eventually_comap] at hg₂
      filter_upwards [continuous_subtype_val.continuousAt.eventually hg₁, hcΨ.eventually hg₃, continuous_subtype_val.continuousAt.eventually ((φ.continuousAt hy).eventually hg₂),
        continuous_subtype_val.continuousAt.eventually (φ.open_source.mem_nhds hy)] with y' h1 h2 h3 h4
      have h5 := h3 ⟨φ y', mem_offFutures_of_mem y'.2 h4⟩ rfl
      rw [mul_smul, mul_smul, ← h1, ← h5, ← F5 y' h4, h2, inv_smul_smul]
    · have hyΞ := F3 y hy
      rw [F2 y hyΞ] at hye'
      obtain ⟨g, hg⟩ := hΞ.2 _ hyΞ hyr e he hye e' he' hye'
      refine ⟨g, ?_⟩
      filter_upwards [hev y hyΞ, continuous_subtype_val.continuousAt.eventually hg] with y' h1 h2
      rw [h1]; exact h2

end Surgery

/-! ## 3. The gluing -/

section General

variable {κ : ℝ} {M : Type*} {N : Type*} {P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] {A : SingularKStructure κ M} {A₁ : SingularKStructure κ N} {D : SingularKStructure κ P}

/-- An isomorphism of record restricts to a smaller open source. -/
theorem isIso_restrOpen {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso A₁ φ) (U : Opens M) : A.IsIso A₁ (φ.restrOpen U U.isOpen) :=
  ⟨fun x hx => hφ.1 x (by rw [OpenPartialHomeomorph.restrOpen_source] at hx; exact hx.1),
    fun x hx => hφ.2 x (by rw [OpenPartialHomeomorph.restrOpen_source] at hx; exact hx.1)⟩

/-- An isomorphism of record from an open set gives an embedding of the restrictions to open sets `W`, `V` with `F(W) ⊆ V`. -/
theorem isIsoEmbedding_restrict {F : OpenPartialHomeomorph M P} (hF : A.IsIso D F) {W : Opens M} [Nonempty W] {V : Opens P} (hW : (W : Set M) ⊆ F.source) (hV : ∀ y ∈ W, F y ∈ V) :
    (A.restrictOpens W).IsIsoEmbedding (D.restrictOpens V) (fun y : W => (⟨F y, hV y y.2⟩ : V)) := by
  have hc : Continuous fun y : W => F y := (F.continuousOn.mono hW).restrict
  have ho : IsOpenEmbedding fun y : W => F y := by
    refine .of_continuous_injective_isOpenMap hc (fun y y' h => Subtype.ext (F.injOn (hW y.2) (hW y'.2) h)) fun O hO => ?_
    have h1 : (fun y : W => F y) '' O = F '' (Subtype.val '' O) := by rw [image_image]
    rw [h1]
    exact F.isOpen_image_of_subset_source (W.isOpen.isOpenMap_subtype_val _ hO) (by rintro _ ⟨y, -, rfl⟩; exact hW y.2)
  have hj : IsOpenEmbedding fun y : W => (⟨F y, hV y y.2⟩ : V) := .of_comp _ V.isOpen.isOpenEmbedding_subtypeVal ho
  refine ⟨hj.toOpenPartialHomeomorph _, IsOpenEmbedding.toOpenPartialHomeomorph_source _ _, IsOpenEmbedding.toOpenPartialHomeomorph_apply _ _, fun x _ => ?_, ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]; exact hF.1 _ (hW x.2)
  · rintro x - hxs _ ⟨e, he, hn, rfl⟩ hxe _ ⟨e', he', hn', rfl⟩ hxe'
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hxe' ⊢
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hxe hxe'
    obtain ⟨g, hg⟩ := hF.2 x (hW x.2) hxs e he hxe e' he' hxe'
    refine ⟨g, (continuous_subtype_val.continuousAt.eventually hg).mono fun y hy => ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_coe, OpenPartialHomeomorph.subtypeRestr_coe]
    exact hy

/-- A point which has a neighbourhood isomorphic to an open part of a singular κ-spacetime has the two properties of `IsSingularKSpacetime`. -/
theorem local_of_isIso (hM : IsSingularKSpacetime κ M A) {χ : OpenPartialHomeomorph M N} (hχ : A.IsIso A₁ χ) {z : N} (hz : z ∈ χ.target) :
    (∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), z ∈ e.source) ∧ (z ∈ A₁.sing → ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S),
      IsLiftedSingularHSSurface S B ∧ ∃ φ : OpenPartialHomeomorph N (Susp S), z ∈ φ.source ∧ A₁.IsIso (B.kSuspStructure κ) φ) := by
  refine ⟨?_, fun hs => ?_⟩
  · obtain ⟨e, he⟩ := hM.1.exists_chart (χ.symm z)
    exact ⟨χ.symm.trans e, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hz, he⟩⟩
  · obtain ⟨S, tS, B, hB, φ, h1, h2⟩ := hM.2 (χ.symm z) ((hχ.1 _ (χ.map_target hz)).1 (by rwa [χ.right_inv hz]))
    exact ⟨S, tS, B, hB, χ.symm.trans φ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hz, h1⟩, hχ.symm.trans h2⟩

/-- **A Hausdorff gluing of two singular κ-spacetimes is one.** -/
theorem isSingularKSpacetime_glue {W M₁ M₂ : Type*} [TopologicalSpace W] [TopologicalSpace M₁] [TopologicalSpace M₂] {B : SingularKStructure κ W} {A₁ : SingularKStructure κ M₁} {A₂ : SingularKStructure κ M₂}
    {j₁ : W → M₁} {j₂ : W → M₂} (h₁ : B.IsIsoEmbedding A₁ j₁) (h₂ : B.IsIsoEmbedding A₂ j₂) (hT : T2Space (Causal.Gluing j₁ j₂)) (hM₁ : IsSingularKSpacetime κ M₁ A₁) (hM₂ : IsSingularKSpacetime κ M₂ A₂) :
    IsSingularKSpacetime κ (Causal.Gluing j₁ j₂) (SingularChartStructure.glue h₁ h₂) := by
  have key : ∀ z : Causal.Gluing j₁ j₂, (∃ e : OpenPartialHomeomorph (Causal.Gluing j₁ j₂) (EuclideanSpace ℝ (Fin 3)), z ∈ e.source) ∧
      (z ∈ (SingularChartStructure.glue h₁ h₂).sing → ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S),
        IsLiftedSingularHSSurface S B ∧ ∃ φ : OpenPartialHomeomorph (Causal.Gluing j₁ j₂) (Susp S), z ∈ φ.source ∧ (SingularChartStructure.glue h₁ h₂).IsIso (B.kSuspStructure κ) φ) := fun z => by
    rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · haveI : Nonempty M₁ := ⟨y⟩
      exact local_of_isIso hM₁ (SingularChartStructure.isIso_glue_ι₁ h₁ h₂) (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact mem_range_self _)
    · haveI : Nonempty M₂ := ⟨y⟩
      exact local_of_isIso hM₂ (SingularChartStructure.isIso_glue_ι₂ h₁ h₂) (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact mem_range_self _)
  exact ⟨⟨hT, fun z => (key z).1⟩, fun z hz => (key z).2 hz⟩

/-- **The identification has a closed graph.** `φ` is defined near `a`; `Φ` is an embedding with closed image of a subset `K` that contains the open part `O` along which one glues. -/
theorem graph_closed {M P X : Type*} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace X] [T2Space M] (φ : OpenPartialHomeomorph M X) {K O : Set X} (Φ : K → P) (hΦ : IsEmbedding Φ) (hc : IsClosed (range Φ))
    {U : Set M} {V : Set P} (hU : ∀ z ∈ φ.source, z ∈ U → φ z ∈ K → φ z ∈ O) (hV : ∀ k : K, Φ k ∈ V → (k : X) ∈ φ.target) {a : M} {b : P} (ha : a ∈ U) (hb : b ∈ V)
    (h : (a, b) ∈ closure {q : M × P | ∃ hz : φ q.1 ∈ K, q.1 ∈ φ.source ∧ Φ ⟨φ q.1, hz⟩ = q.2}) :
    ∃ hz : φ a ∈ K, a ∈ φ.source ∧ φ a ∈ O ∧ Φ ⟨φ a, hz⟩ = b := by
  have hbr : b ∈ range Φ := by
    have h1 : (a, b) ∈ closure (Prod.snd ⁻¹' range Φ : Set (M × P)) := closure_mono (by rintro q ⟨hz, -, h⟩; exact ⟨_, h⟩) h
    rwa [(hc.preimage continuous_snd).closure_eq] at h1
  obtain ⟨k, rfl⟩ := hbr
  have hk := hV k hb
  have key : a = φ.symm k := by
    by_contra hne
    obtain ⟨A, B, hA, hB, haA, hkB, hd⟩ := t2_separation hne
    have hB' : ∀ᶠ x in 𝓝 (k : X), φ.symm x ∈ B := (φ.continuousAt_symm hk).eventually (hB.mem_nhds hkB)
    have hB2 : ∀ᶠ x : K in 𝓝 k, φ.symm (x : X) ∈ B := continuous_subtype_val.continuousAt.eventually hB'
    rw [hΦ.nhds_eq_comap, eventually_comap] at hB2
    obtain ⟨q, ⟨h1, h2⟩, hz, h3, h5⟩ := mem_closure_iff_nhds.1 h _ (prod_mem_nhds (hA.mem_nhds haA) hB2)
    have h6 := h2 ⟨φ q.1, hz⟩ h5
    rw [φ.left_inv h3] at h6
    exact disjoint_left.1 hd h1 h6
  have hs : a ∈ φ.source := key ▸ φ.map_target hk
  have hφ : φ a = k := by rw [key, φ.right_inv hk]
  have hz : φ a ∈ K := hφ ▸ k.2
  exact ⟨hz, hs, hU a hs ha hz, by congr 1; exact Subtype.ext hφ⟩

end General

/-! ## 4. The surgery backwards -/

section Main

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {C₀ M' : Opens M}

/-- **A spacetime with conical singularities containing only one interaction between particles** (l.3064–3066), the point `p₀`: a singular AdS spacetime of record, `p₀` an interaction, every other singular point on a time-like singular line. « Homeomorphic to `S × ℝ` » is not asked. -/
structure IsOneInteractionSpacetime (𝓐 : SingularKStructure (-1) M) (p₀ : M) : Prop where
  spacetime : IsSingularAdSSpacetime M 𝓐
  interaction : 𝓐.IsInteraction p₀
  particles : ∀ x ∈ 𝓐.sing, x ≠ p₀ → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), 𝓐.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : Causal.Minkowski 2) < 0

/-- **The closed cones of `p₀` in `C₀` are closed in `M'`** (`isClosed_cones_iff`: no point of `M' ∖ C₀` is a limit of them). -/
def ConesClosed (φ : OpenPartialHomeomorph M (Susp S)) (B : LiftedSingularHSStructure S) (C₀ M' : Opens M) : Prop := IsClosed {y : M' | (y : M) ∈ C₀ ∧ φ y ∈ closedCones B}

/-- `φ` read on `M'`, with source `C₀`. -/
def localChart (φ : OpenPartialHomeomorph M (Susp S)) (C₀ M' : Opens M) (p : M') : OpenPartialHomeomorph M' (Susp S) :=
  (M'.openPartialHomeomorphSubtypeCoe ⟨p⟩).trans (φ.restrOpen C₀ C₀.isOpen)

theorem localChart_apply (p y : M') : localChart φ C₀ M' p y = φ y := rfl

theorem mem_localChart_source {p y : M'} (h : (C₀ : Set M) ⊆ φ.source) : y ∈ (localChart φ C₀ M' p).source ↔ (y : M) ∈ C₀ := by
  rw [localChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source, Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter, mem_preimage, Opens.openPartialHomeomorphSubtypeCoe_coe]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨h h1, h1⟩⟩

theorem mem_localChart_target {p : M'} (h : (C₀ : Set M) ⊆ φ.source) (h1 : C₀ ≤ M') {z : Susp S} : z ∈ (localChart φ C₀ M' p).target ↔ z ∈ φ '' C₀ := by
  constructor
  · intro hz
    have h2 := (localChart φ C₀ M' p).map_target hz
    exact ⟨_, (mem_localChart_source h).1 h2, (localChart φ C₀ M' p).right_inv hz⟩
  · rintro ⟨y, hy, rfl⟩
    exact (localChart φ C₀ M' p).map_source (x := ⟨y, h1 hy⟩) ((mem_localChart_source h).2 hy)

theorem isIso_localChart (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (p : M') : (𝓐.restrictOpens M').IsIso (B.kSuspStructure (-1)) (localChart φ C₀ M' p) :=
  (𝓐.isIso_restrictOpens_incl M' ⟨p⟩).trans (isIso_restrOpen hφ C₀)

/-- Every neighbourhood of `p₀` has points off the closed cones. -/
theorem exists_mem_offCone (hA : IsRegularSphere B.toSingular) (hx : φ p₀ ∈ (Susp.O : Set (Susp S))) (h : (C₀ : Set M) ⊆ φ.source) (hp : p₀ ∈ C₀) : ∃ y ∈ C₀, φ y ∈ suspCone B.toSingular.dsPart := by
  obtain ⟨-, σ, hσ⟩ := isOpen_dsPart hA
  have hc : Continuous fun r : ℝ≥0 => Susp.mk (σ, r) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have h0 : Susp.mk (σ, 0) = φ p₀ := Susp.eq_of_mem_O rfl hx
  have h1 : φ '' C₀ ∈ 𝓝 (Susp.mk (σ, 0)) := by rw [h0]; exact (φ.isOpen_image_of_subset_source C₀.isOpen h).mem_nhds ⟨_, hp, rfl⟩
  obtain ⟨r, ⟨y, hy, h2⟩, h3⟩ := (((hc.tendsto 0).eventually h1).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[>] 0)).exists
  exact ⟨y, hy, by rw [h2]; exact ⟨(σ, r), ⟨hσ, h3⟩, rfl⟩⟩

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {Φ : offFutures B (φ p₀) → ParticleSpace θ}

/-- **The gluing** (l.3084–3087): `M⁰` is `M'` less the closed cones of `p₀` in `C₀`, glued with `C = V`, an open subset of `𝒫_θ`. -/
theorem exists_surgery (hM : IsSingularAdSSpacetime M 𝓐)
    (hpart : ∀ x ∈ 𝓐.sing, x ≠ p₀ → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), 𝓐.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : Causal.Minkowski 2) < 0)
    (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hx : φ p₀ ∈ (Susp.O : Set (Susp S))) (key : IsKeyEmbedding B (φ p₀) t₀ Φ)
    (hp : p₀ ∈ C₀) (hCM : C₀ ≤ M') (hCφ : (C₀ : Set M) ⊆ φ.source) (hcl : ConesClosed φ B C₀ M')
    {V : Opens (ParticleSpace θ)} (hV : ∀ z : offFutures B (φ p₀), Φ z ∈ V ↔ (z : Susp S) ∈ φ '' C₀) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (A₀ : SingularKStructure (-1) N), IsSingularAdSSpacetime N A₀ ∧ A₀.IsParticleStructure ∧
      ∃ (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (Ψ : offCones B (φ p₀) (localChart φ C₀ M' ⟨p₀, hCM hp⟩) → N), ψ.target = V ∧
        IsSurgery A₀ ψ (𝓐.restrictOpens M') (localChart φ C₀ M' ⟨p₀, hCM hp⟩) B (φ p₀) t₀ Φ Ψ := by
  haveI := hM.1.t2Space
  obtain ⟨Θ, t1, t2, t3, t4⟩ := key.exists_isIso hB hA hx
  -- the two open pieces and the overlap
  let U : Opens M := ⟨Subtype.val '' {y : M' | (y : M) ∈ C₀ ∧ φ y ∈ closedCones B}ᶜ, M'.isOpen.isOpenMap_subtype_val _ hcl.isOpen_compl⟩
  have hU : ∀ y, y ∈ U ↔ y ∈ M' ∧ ¬ (y ∈ C₀ ∧ φ y ∈ closedCones B) := fun y =>
    ⟨by rintro ⟨y, h1, rfl⟩; exact ⟨y.2, h1⟩, fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩⟩
  let W : Opens M := ⟨(φ.source ∩ φ ⁻¹' suspCone B.toSingular.dsPart) ∩ C₀, (φ.isOpen_inter_preimage (SurgeryKey.isOpen_suspCone (isOpen_dsPart hA).1)).inter C₀.isOpen⟩
  have hW : ∀ y, y ∈ W ↔ y ∈ C₀ ∧ φ y ∈ suspCone B.toSingular.dsPart := fun y => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hCφ h.1, h.2⟩, h.1⟩⟩
  have hWU : W ≤ U := fun y hy => (hU y).2 ⟨hCM ((hW y).1 hy).1, fun h => h.2 ((hW y).1 hy).2⟩
  haveI : Nonempty W := by obtain ⟨y, h1, h2⟩ := exists_mem_offCone hA hx hCφ hp; exact ⟨⟨y, (hW y).2 ⟨h1, h2⟩⟩⟩
  have hsub := suspCone_dsPart_subset hB hx
  have hΘ : ∀ y (hy : y ∈ W), Θ (φ y) = Φ ⟨φ y, hsub ((hW y).1 hy).2⟩ := fun y hy => t3 ⟨φ y, hsub ((hW y).1 hy).2⟩ ((hW y).1 hy).2
  have hFW : (W : Set M) ⊆ (φ.trans Θ).source := fun y hy => by rw [OpenPartialHomeomorph.trans_source, t1]; exact hy.1
  have hFV : ∀ y ∈ W, (φ.trans Θ) y ∈ V := fun y hy => by
    show Θ (φ y) ∈ V
    rw [hΘ y hy]; exact (hV _).2 ⟨y, ((hW y).1 hy).1, rfl⟩
  have h₁ := 𝓐.isIsoEmbedding_opensIncl hWU
  have h₂ := isIsoEmbedding_restrict (hφ.trans t4) hFW hFV
  set j₂ : W → V := fun y => ⟨(φ.trans Θ) y, hFV y y.2⟩ with hj₂
  have i₁ := h₁.isOpenEmbedding.injective
  have i₂ := h₂.isOpenEmbedding.injective
  -- Hausdorff
  have hT : T2Space (Causal.Gluing (opensIncl hWU) j₂) := by
    refine (Causal.Gluing.t2Space_iff h₁.isOpenEmbedding h₂.isOpenEmbedding).2 ⟨inferInstance, inferInstance, ?_⟩
    rw [← closure_subset_iff_isClosed]
    rintro ⟨a, b⟩ hab
    have hc : Continuous fun q : U × V => ((q.1 : M), (q.2 : ParticleSpace θ)) := (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have h1 := map_mem_closure (t := {q : M × ParticleSpace θ | ∃ hz : (φ.restrOpen C₀ C₀.isOpen) q.1 ∈ offFutures B (φ p₀), q.1 ∈ (φ.restrOpen C₀ C₀.isOpen).source ∧ Φ ⟨(φ.restrOpen C₀ C₀.isOpen) q.1, hz⟩ = q.2}) hc hab
      (by rintro _ ⟨w, rfl⟩
          have h2 := (hW _).1 w.2
          exact ⟨hsub h2.2, by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hCφ h2.1, h2.1⟩, (hΘ _ w.2).symm⟩)
    obtain ⟨hz, h2, h3, h4⟩ := graph_closed (φ.restrOpen C₀ C₀.isOpen) (O := suspCone B.toSingular.dsPart) Φ key.emb.embedding (by rw [key.range]; exact (isOpen_particleCones θ t₀).isClosed_compl) (U := U) (V := V)
      (fun z h2 h3 _ => by
        rw [OpenPartialHomeomorph.restrOpen_source] at h2
        by_contra h4
        exact ((hU z).1 h3).2 ⟨h2.2, h4⟩)
      (fun k hk => by
        obtain ⟨y, h2, h3⟩ := (hV k).1 hk
        rw [← h3]
        exact (φ.restrOpen C₀ C₀.isOpen).map_source (x := y) (by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hCφ h2, h2⟩)) a.2 b.2 h1
    rw [OpenPartialHomeomorph.restrOpen_source] at h2
    have h5 : (a : M) ∈ W := (hW _).2 ⟨h2.2, h3⟩
    exact ⟨⟨a, h5⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext ((hΘ _ h5).trans h4))⟩
  haveI : Nonempty U := ⟨⟨_, hWU (Classical.arbitrary W).2⟩⟩
  haveI : Nonempty V := ⟨j₂ (Classical.arbitrary W)⟩
  haveI nM : Nonempty M' := ⟨⟨p₀, hCM hp⟩⟩
  set A₀ := SingularChartStructure.glue h₁ h₂ with hA₀
  let I₁ := (SingularChartStructure.isOpenEmbedding_glue_ι₁ h₁ h₂).toOpenPartialHomeomorph _
  let I₂ := (SingularChartStructure.isOpenEmbedding_glue_ι₂ h₁ h₂).toOpenPartialHomeomorph _
  have hI₁ : (𝓐.restrictOpens U).IsIso A₀ I₁ := SingularChartStructure.isIso_glue_ι₁ h₁ h₂
  have hI₂ : ((particleStructure θ).restrictOpens V).IsIso A₀ I₂ := SingularChartStructure.isIso_glue_ι₂ h₁ h₂
  let ψ : OpenPartialHomeomorph (Causal.Gluing (opensIncl hWU) j₂) (ParticleSpace θ) := I₂.symm.trans (V.openPartialHomeomorphSubtypeCoe inferInstance)
  have hψ1 : ∀ z, z ∈ ψ.source ↔ ∃ v, Causal.Gluing.ι₂ (opensIncl hWU) j₂ v = z := fun z => by
    simp only [ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_source, preimage_univ, inter_univ]
    simp only [I₂, IsOpenEmbedding.toOpenPartialHomeomorph_target]; rfl
  have hψ2 : ∀ v : V, ψ (Causal.Gluing.ι₂ (opensIncl hWU) j₂ v) = v := fun v => by
    show ((I₂.symm (I₂ v) : V) : ParticleSpace θ) = v
    rw [I₂.left_inv (by simp [I₂])]
  have hψ3 : ψ.target = V := by
    ext w
    constructor
    · intro hw
      obtain ⟨v, hv⟩ := (hψ1 _).1 (ψ.map_target hw)
      have := hψ2 v
      rw [hv, ψ.right_inv hw] at this
      rw [this]; exact v.2
    · intro hw
      have := ψ.map_source ((hψ1 _).2 ⟨⟨w, hw⟩, rfl⟩)
      rwa [hψ2] at this
  let Ξ : OpenPartialHomeomorph M' (Causal.Gluing (opensIncl hWU) j₂) := ((M'.openPartialHomeomorphSubtypeCoe nM).trans (U.openPartialHomeomorphSubtypeCoe inferInstance).symm).trans I₁
  have hUt : ∀ y : M, y ∈ U → (U.openPartialHomeomorphSubtypeCoe inferInstance).symm y = y := fun y hy => by
    have := (U.openPartialHomeomorphSubtypeCoe inferInstance).right_inv (x := y) (by rw [Opens.openPartialHomeomorphSubtypeCoe_target]; exact hy)
    exact this
  have hΞ1 : ∀ y : M', y ∈ Ξ.source ↔ (y : M) ∈ U := fun y => by
    simp only [Ξ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_source, Opens.openPartialHomeomorphSubtypeCoe_target, univ_inter, I₁, IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    rfl
  have hΞ2 : ∀ (y : M') (hy : (y : M) ∈ U), Ξ y = Causal.Gluing.ι₁ (opensIncl hWU) j₂ ⟨y, hy⟩ := fun y hy => congrArg (Causal.Gluing.ι₁ (opensIncl hWU) j₂) (Subtype.ext (hUt y hy))
  have hΞ3 : ∀ z, z ∈ Ξ.target ↔ ∃ u, Causal.Gluing.ι₁ (opensIncl hWU) j₂ u = z := fun z => by
    constructor
    · intro hz
      have h1 := (hΞ1 _).1 (Ξ.map_target hz)
      exact ⟨⟨_, h1⟩, by rw [← hΞ2 _ h1, Ξ.right_inv hz]⟩
    · rintro ⟨u, rfl⟩
      have h1 := ((hU _).1 u.2).1
      have := Ξ.map_source ((hΞ1 ⟨u, h1⟩).2 u.2)
      rwa [hΞ2 ⟨u, h1⟩ u.2] at this
  have hL := fun y => mem_localChart_source (φ := φ) (C₀ := C₀) (M' := M') (p := ⟨p₀, hCM hp⟩) (y := y) hCφ
  have hP : A₀.IsParticleStructure := by
    refine SingularChartStructure.IsParticleStructure.pairGlue h₁ h₂ (fun u hu => ?_) (SingularChartStructure.IsParticleStructure.restrictOpens isParticleStructure_particle)
    have hne : (u : M) ≠ p₀ := fun h => ((hU _).1 u.2).2 (by rw [h]; exact ⟨hp, mem_closedCones_of_eq_vertex hx⟩)
    obtain ⟨L, tL, C, Δ, k1, k2⟩ := hpart u hu hne
    exact ⟨L, tL, C, Δ, k1.restrictOpens, k2⟩
  obtain ⟨Ψ, hΨ, -⟩ := exists_isSurgery (A₀ := A₀) (ψ := ψ) (A' := 𝓐.restrictOpens M') (φ := localChart φ C₀ M' ⟨p₀, hCM hp⟩) hB hx key (hI₂.symm.trans ((particleStructure θ).isIso_restrictOpens_incl V _)) (isIso_localChart hφ _)
    ((mem_localChart_target hCφ hCM).2 ⟨p₀, hp, rfl⟩) (fun z => by rw [hψ3, mem_localChart_target hCφ hCM]; exact hV z)
    (Ξ := Ξ) (((𝓐.isIso_restrictOpens_incl M' _).trans (𝓐.isIso_restrictOpens_incl U _).symm).trans hI₁)
    (by ext y
        rw [hΞ1, hU, mem_compl_iff, mem_inter_iff, hL]
        exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩)
    (by ext z
        rw [hΞ3]
        constructor
        · rintro ⟨u, rfl⟩ ⟨h1, h2⟩
          obtain ⟨v, hv⟩ := (hψ1 _).1 h1
          rw [mem_preimage, ← hv, hψ2] at h2
          obtain ⟨w, -, rfl⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hv.symm
          have h3 : (φ.trans Θ) w ∈ Θ.target := Θ.map_source (hFW w.2).2
          rw [t2] at h3
          exact h3 h2
        · intro hz
          rcases Causal.Gluing.exists_ι z with ⟨u, rfl⟩ | ⟨v, rfl⟩
          · exact ⟨u, rfl⟩
          · have h1 : (v : ParticleSpace θ) ∉ closedParticleCones θ t₀ := fun h => hz ⟨(hψ1 _).2 ⟨v, rfl⟩, by rw [mem_preimage, hψ2]; exact h⟩
            obtain ⟨k, hk⟩ : (v : ParticleSpace θ) ∈ range Φ := by rw [key.range]; exact fun h => h1 (particleCones_subset θ t₀ h)
            obtain ⟨y, hy, hyk⟩ := (hV k).1 (hk ▸ v.2)
            have h2 : φ y ∈ suspCone B.toSingular.dsPart := by
              by_contra h3
              rw [hyk] at h3
              exact h1 (hk ▸ (key.cone k).2 h3)
            have hyW : y ∈ W := (hW y).2 ⟨hy, h2⟩
            refine ⟨opensIncl hWU ⟨y, hyW⟩, (Causal.Gluing.ι₁_j₁ _).trans (congrArg _ (Subtype.ext ?_))⟩
            refine (hΘ y hyW).trans (Eq.trans ?_ hk)
            exact congrArg Φ (Subtype.ext hyk))
    (fun y h1 h2 h3 => by
      have h4 := (hΞ1 y).1 h2
      have h5 : (y : M) ∈ C₀ := (hL y).1 h1
      have hyW : (y : M) ∈ W := (hW y).2 ⟨h5, by by_contra h6; exact ((hU _).1 h4).2 ⟨h5, h6⟩⟩
      have h6 : Ξ y = Causal.Gluing.ι₂ (opensIncl hWU) j₂ (j₂ ⟨y, hyW⟩) := (hΞ2 y h4).trans (Causal.Gluing.ι₁_j₁ (⟨y, hyW⟩ : W))
      rw [h6, hψ2]
      exact ⟨(hψ1 _).2 ⟨_, rfl⟩, hΘ y hyW⟩)
    (fun y h1 h2 => by
      have h4 := (hΞ1 y).1 h1
      rw [hΞ2 y h4] at h2
      obtain ⟨v, hv⟩ := (hψ1 _).1 h2
      obtain ⟨w, h5, -⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hv.symm
      have h6 : (w : M) = y := congrArg Subtype.val h5
      exact (hL y).2 (h6 ▸ ((hW _).1 w.2).1))
  exact ⟨_, inferInstance, A₀, isSingularKSpacetime_glue h₁ h₂ hT (hM.restrictOpens U) (isSingularAdSSpacetime_particle.restrictOpens V), hP, ψ, Ψ, hψ3, hΨ⟩

end Main

/-! ## 5. Which `M'`, and which `C` -/

section Places

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {C₀ M' : Opens M}

theorem isClosed_closedCones (hA : IsRegularSphere B.toSingular) : IsClosed (closedCones B) := (SurgeryKey.isOpen_suspCone (isOpen_dsPart hA).1).isClosed_compl

/-- The closed cones of `p₀` in `C₀` are closed in `M'` if and only if every limit of them in `M'` is in `C₀`. -/
theorem isClosed_cones_iff (hA : IsRegularSphere B.toSingular) (hCφ : (C₀ : Set M) ⊆ φ.source) :
    ConesClosed φ B C₀ M' ↔ ∀ y ∈ M', y ∈ closure {y : M | y ∈ C₀ ∧ φ y ∈ closedCones B} → y ∈ C₀ := by
  have hpre : {y : M' | (y : M) ∈ C₀ ∧ φ y ∈ closedCones B} = Subtype.val ⁻¹' {y : M | y ∈ C₀ ∧ φ y ∈ closedCones B} := rfl
  constructor
  · intro h y hy hcl
    obtain ⟨t, ht, h1⟩ := isClosed_induced_iff.1 h
    have h2 : ({y : M | y ∈ C₀ ∧ φ y ∈ closedCones B} ∩ M' : Set M) ⊆ t := fun z hz => by
      have : (⟨z, hz.2⟩ : M') ∈ Subtype.val ⁻¹' t := by rw [h1]; exact hz.1
      exact this
    have h3 : y ∈ closure ({y : M | y ∈ C₀ ∧ φ y ∈ closedCones B} ∩ M' : Set M) := by
      rw [inter_comm]; exact M'.isOpen.inter_closure ⟨hy, hcl⟩
    have h4 : (⟨y, hy⟩ : M') ∈ Subtype.val ⁻¹' t := closure_minimal h2 ht h3
    rw [h1] at h4
    exact h4.1
  · intro h
    refine isClosed_of_closure_subset fun y hy => ?_
    have h1 : (y : M) ∈ closure {y : M | y ∈ C₀ ∧ φ y ∈ closedCones B} := map_mem_closure continuous_subtype_val hy fun z hz => hz
    have h2 := h y y.2 h1
    refine ⟨h2, ?_⟩
    have h3 : φ y ∈ closure (closedCones B) := by
      refine mem_closure_iff_nhds.2 fun t ht => ?_
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 h1 _ (φ.continuousAt (hCφ h2) ht)
      exact ⟨φ z, hz1, hz2.2⟩
    rwa [(isClosed_closedCones hA).closure_eq] at h3

/-- **For the retract of l.3084–3085.** If the closed caps of `C₀`, where its frontier meets the closed cones of `p₀`, are in the frontier of the open set `M' ⊇ C₀`, then the closed cones of `p₀` in `C₀` are closed in `M'`. -/
theorem conesClosed_of_caps (hA : IsRegularSphere B.toSingular) (hCφ : closure (C₀ : Set M) ⊆ φ.source) (h : frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ⊆ frontier (M' : Set M)) : ConesClosed φ B C₀ M' := by
  refine (isClosed_cones_iff hA (subset_closure.trans hCφ)).2 fun y hy hcl => ?_
  by_contra hyC
  have h1 : y ∈ closure (C₀ : Set M) := closure_mono (fun z hz => hz.1) hcl
  have h2 : φ y ∈ closure (closedCones B) := by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hcl _ (φ.continuousAt (hCφ h1) ht)
    exact ⟨φ z, hz1, hz2.2⟩
  rw [(isClosed_closedCones hA).closure_eq] at h2
  have h3 := h ⟨by rw [C₀.isOpen.frontier_eq]; exact ⟨h1, hyC⟩, h2⟩
  rw [M'.isOpen.frontier_eq] at h3
  exact h3.2 hy

/-- The caps as they are printed, `∂±C₀ = ∂C₀ ∩ I^±(p₀)` (l.3024), if their closure contains the points of `∂C₀` on the light cone. -/
theorem conesClosed_of_printed_caps {x : Susp S} (hA : IsRegularSphere B.toSingular) (hCφ : closure (C₀ : Set M) ⊆ φ.source) (h : frontier (C₀ : Set M) ∩ φ ⁻¹' (offFutures B x)ᶜ ⊆ frontier (M' : Set M))
    (hedge : frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ⊆ closure (frontier (C₀ : Set M) ∩ φ ⁻¹' (offFutures B x)ᶜ)) : ConesClosed φ B C₀ M' :=
  conesClosed_of_caps hA hCφ (hedge.trans (closure_minimal h isClosed_frontier))

/-- In `e(Σ)`, `Σ` compact, a neighbourhood of the vertex contains a closed ball `{r ≤ ε}`. -/
theorem exists_closedBall {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {G : Set (Susp S)} (hG : G ∈ 𝓝 x) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ z : Susp S, z.r ≤ ε → z ∈ G := by
  obtain ⟨ε, hε, h⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 hG
  obtain ⟨δ, h1, h2⟩ := exists_between hε
  exact ⟨δ, h1, fun z hz => h (show z.r < ε from hz.trans_lt h2)⟩

/-- **Such `M'` exist in every Hausdorff `M̂`**: for every neighbourhood `N` of `p₀` there are `C₀ ⊆ N` and an open `M'` which contains `M̂ ∖ N`; `M̂ ∖ M'` is the image, by an embedding of `Σ`, `σ ↦ φ⁻¹[σ, ε]`, of the complement of the de Sitter part.
The closed caps of `C₀` are in the frontier of `M'`, and the caps as printed are dense in them. -/
theorem exists_place [T2Space M] (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hp₀ : p₀ ∈ φ.source) (hx : φ p₀ ∈ (Susp.O : Set (Susp S))) {N : Set M} (hN : N ∈ 𝓝 p₀) :
    ∃ C₀ M' : Opens M, (p₀ ∈ C₀ ∧ C₀ ≤ M' ∧ (C₀ : Set M) ⊆ N ∧ Nᶜ ⊆ (M' : Set M)) ∧ ConesClosed φ B C₀ M' ∧
      (∃ i : S → M, IsClosedEmbedding i ∧ ((M' : Set M)ᶜ = i '' (B.toSingular.dsPart)ᶜ) ∧ ∃ ε : ℝ≥0, 0 < ε ∧ ∀ σ, i σ ∈ φ.source ∧ φ (i σ) = Susp.mk (σ, ε)) ∧
      closure (C₀ : Set M) ⊆ φ.source ∧ frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ⊆ frontier (M' : Set M) ∧
      frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ⊆ closure (frontier (C₀ : Set M) ∩ φ ⁻¹' (offFutures B (φ p₀))ᶜ) := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  have hG : φ '' (interior N ∩ φ.source) ∈ 𝓝 (φ p₀) :=
    (φ.isOpen_image_of_subset_source (isOpen_interior.inter φ.open_source) inter_subset_right).mem_nhds ⟨p₀, ⟨mem_interior_iff_mem_nhds.2 hN, hp₀⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := exists_closedBall hx hG
  have hsymm : ∀ z : Susp S, z.r ≤ ε → z ∈ φ.target ∧ φ.symm z ∈ interior N ∧ φ.symm z ∈ φ.source ∧ φ (φ.symm z) = z := fun z hz => by
    obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hball z hz
    rw [φ.left_inv h2]; exact ⟨φ.map_source h2, h1, h2, rfl⟩
  let i : S → M := fun σ => φ.symm (Susp.mk (σ, ε))
  have hi : ∀ σ, i σ ∈ φ.source ∧ φ (i σ) = Susp.mk (σ, ε) := fun σ => (hsymm _ le_rfl).2.2
  have hiN : ∀ σ, i σ ∈ interior N := fun σ => (hsymm (Susp.mk (σ, ε)) le_rfl).2.1
  have hic : Continuous i := φ.continuousOn_symm.comp_continuous (Susp.continuous_mk_left ε) fun σ => (hsymm (Susp.mk (σ, ε)) le_rfl).1
  have hii : Function.Injective i := fun σ τ h => congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos ((hi σ).2.symm.trans ((congrArg φ h).trans (hi τ).2)) hε)
  have hie : IsClosedEmbedding i := hic.isClosedEmbedding hii
  have hD : IsClosed (i '' (B.toSingular.dsPart)ᶜ) := hie.isClosedMap _ (isOpen_dsPart hA).1.isClosed_compl
  let C₀ : Opens M := ⟨φ.source ∩ φ ⁻¹' {z | z.r < ε}, φ.isOpen_inter_preimage (isOpen_lt Susp.continuous_r continuous_const)⟩
  let M' : Opens M := ⟨(i '' (B.toSingular.dsPart)ᶜ)ᶜ, hD.isOpen_compl⟩
  have hCN : (C₀ : Set M) ⊆ interior N := fun y hy => by
    have := (hsymm (φ y) (le_of_lt hy.2)).2.1
    rwa [φ.left_inv hy.1] at this
  -- the closed ball is compact
  have hK : IsCompact (φ.symm '' {z : Susp S | z.r ≤ ε}) := by
    have h1 : {z : Susp S | z.r ≤ ε} = Susp.mk '' (univ ×ˢ Icc 0 ε) := by
      ext z
      constructor
      · intro hz; exact ⟨(z.dir, z.r), ⟨trivial, zero_le, hz⟩, Susp.mk_dir_r z⟩
      · rintro ⟨q, ⟨-, -, h⟩, rfl⟩; exact h
    refine IsCompact.image_of_continuousOn ?_ (φ.continuousOn_symm.mono fun z hz => (hsymm z hz).1)
    rw [h1]; exact (isCompact_univ.prod isCompact_Icc).image Susp.continuous_mk
  have hclC : closure (C₀ : Set M) ⊆ φ.symm '' {z : Susp S | z.r ≤ ε} :=
    closure_minimal (fun y hy => ⟨φ y, (show (φ y).r ≤ ε from le_of_lt hy.2), φ.left_inv hy.1⟩) hK.isClosed
  have hclφ : closure (C₀ : Set M) ⊆ φ.source := hclC.trans (by rintro _ ⟨z, hz, rfl⟩; exact (hsymm z hz).2.2.1)
  have hlim : ∀ σ, i σ ∈ closure (C₀ : Set M) := fun σ => by
    have hc : ContinuousWithinAt (fun r : ℝ≥0 => φ.symm (Susp.mk (σ, r))) (Iio ε) ε := by
      have h1 : Continuous fun r : ℝ≥0 => Susp.mk (σ, r) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
      exact (ContinuousAt.comp (f := fun r : ℝ≥0 => Susp.mk (σ, r)) (g := φ.symm) (φ.continuousAt_symm (hsymm _ le_rfl).1) h1.continuousAt).continuousWithinAt
    refine hc.mem_closure (by rw [closure_Iio' (show (Iio ε).Nonempty from ⟨0, hε⟩)]; exact self_mem_Iic) fun r hr => ?_
    have h2 := hsymm (Susp.mk (σ, r)) (le_of_lt hr)
    exact ⟨h2.2.2.1, by rw [mem_preimage, h2.2.2.2]; exact hr⟩
  have hfr : ∀ y, y ∈ frontier (C₀ : Set M) ↔ ∃ σ, i σ = y := fun y => by
    rw [C₀.isOpen.frontier_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨z, hz, rfl⟩ := hclC h1
      have h3 := hsymm z hz
      have h4 : z.r = ε := le_antisymm hz (not_lt.1 fun h => h2 ⟨h3.2.2.1, by rw [mem_preimage, h3.2.2.2]; exact h⟩)
      exact ⟨z.dir, by show φ.symm (Susp.mk (z.dir, ε)) = _; rw [← h4, Susp.mk_dir_r]⟩
    · rintro ⟨σ, rfl⟩
      refine ⟨hlim σ, fun h => ?_⟩
      have h1 := h.2
      rw [mem_preimage, (hi σ).2] at h1
      exact lt_irrefl _ (show ε < ε from h1)
  have hcone : ∀ σ, φ (i σ) ∈ closedCones B ↔ σ ∉ B.toSingular.dsPart := fun σ => by
    rw [(hi σ).2, closedCones, mem_compl_iff, LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos hε]
    exact ⟨fun h h1 => h ⟨hε, h1⟩, fun h h1 => h h1.2⟩
  have hCM : C₀ ≤ M' := by
    rintro y hy ⟨σ, -, rfl⟩
    have h1 := hy.2
    rw [mem_preimage, (hi σ).2] at h1
    exact lt_irrefl _ (show ε < ε from h1)
  have hcaps : frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ⊆ frontier (M' : Set M) := by
    rintro y ⟨h1, h2⟩
    obtain ⟨σ, rfl⟩ := (hfr y).1 h1
    rw [M'.isOpen.frontier_eq]
    exact ⟨closure_mono hCM (hlim σ), fun h => h ⟨σ, (hcone σ).1 h2, rfl⟩⟩
  refine ⟨C₀, M', ⟨⟨hp₀, by rw [mem_preimage]; show (φ p₀).r < ε; rw [show (φ p₀).r = 0 from hx]; exact hε⟩, hCM, hCN.trans interior_subset, fun y hy => ?_⟩, conesClosed_of_caps hA hclφ hcaps,
    ⟨i, hie, compl_compl _, ε, hε, hi⟩, hclφ, hcaps, ?_⟩
  · rintro ⟨σ, -, rfl⟩; exact hy (interior_subset (hiN σ))
  · rintro y ⟨h1, h2⟩
    obtain ⟨σ, rfl⟩ := (hfr y).1 h1
    -- the open hyperbolic parts are dense in the complement of the de Sitter part
    have h3 : σ ∈ closure (B.toSingular.hypPart true ∪ B.toSingular.hypPart false) := by
      have h4 := (hcone σ).1 h2
      obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
      have h5 : σ ∈ T ∪ Hm ∪ Hp ∪ Cm ∪ Cp := by rw [hP.cover]; trivial
      have hsub : ∀ b, ∀ H ∈ B.toSingular.hypRegions b, H ⊆ B.toSingular.hypPart b := fun b H hH => by
        obtain ⟨p, -, rfl⟩ := hH; exact connectedComponentIn_subset _ _
      have hm := hsub false Hm (by rw [hP.past]; rfl)
      have hp := hsub true Hp (by rw [hP.future]; rfl)
      rw [(parts_of_picture hA hP).1] at h4
      rcases h5 with (((h5 | h5) | h5) | h5) | h5
      · exact absurd h5 h4
      · exact subset_closure (Or.inr (hm h5))
      · exact subset_closure (Or.inl (hp h5))
      · exact closure_mono (hm.trans subset_union_right) (frontier_subset_closure (hP.frontier_past ▸ h5))
      · exact closure_mono (hp.trans subset_union_left) (frontier_subset_closure (hP.frontier_future ▸ h5))
    refine map_mem_closure hic h3 fun τ hτ => ⟨(hfr _).2 ⟨τ, rfl⟩, ?_⟩
    rw [mem_preimage, (hi τ).2, offFutures, compl_compl, LiftedSingularHSStructure.ownChronFuture_vertex hB hx, LiftedSingularHSStructure.ownChronPast_vertex hB hx]
    rcases hτ with hτ | hτ
    · exact Or.inl ⟨(τ, ε), ⟨hτ, hε⟩, rfl⟩
    · exact Or.inr ⟨(τ, ε), ⟨hτ, hε⟩, rfl⟩

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {Φ : offFutures B (φ p₀) → ParticleSpace θ}

/-- **`C`**: the image by `Φ` of the part of `φ(C₀)` off `I⁺(p₀) ∪ I⁻(p₀)`, with the whole of `I⁺(p) ∪ I⁻(p)`, is open in `𝒫_θ`, and corresponds to `C₀` by `Φ`. -/
theorem exists_open_piece (key : IsKeyEmbedding B (φ p₀) t₀ Φ) (hCφ : (C₀ : Set M) ⊆ φ.source) :
    ∃ V : Opens (ParticleSpace θ), (V : Set (ParticleSpace θ)) = Φ '' {z | (z : Susp S) ∈ φ '' C₀} ∪ particleCones θ t₀ ∧ ∀ z : offFutures B (φ p₀), Φ z ∈ V ↔ (z : Susp S) ∈ φ '' C₀ := by
  have ho : IsOpen {z : offFutures B (φ p₀) | (z : Susp S) ∈ φ '' C₀} := (φ.isOpen_image_of_subset_source C₀.isOpen hCφ).preimage continuous_subtype_val
  obtain ⟨O, hO, h1⟩ := key.emb.embedding.isInducing.isOpen_iff.1 ho
  have h2 : ∀ z, Φ z ∉ particleCones θ t₀ := fun z h => by
    have : Φ z ∈ range Φ := mem_range_self z
    rw [key.range] at this; exact this h
  have h3 : ∀ z, Φ z ∈ O ↔ (z : Susp S) ∈ φ '' C₀ := fun z => by
    change z ∈ Φ ⁻¹' O ↔ _; rw [h1]; rfl
  have h4 : Φ '' {z | (z : Susp S) ∈ φ '' C₀} ∪ particleCones θ t₀ = O ∪ particleCones θ t₀ := by
    ext w
    constructor
    · rintro (⟨z, hz, rfl⟩ | h)
      · exact Or.inl ((h3 z).2 hz)
      · exact Or.inr h
    · rintro (h | h)
      · by_cases hw : w ∈ particleCones θ t₀
        · exact Or.inr hw
        · obtain ⟨z, rfl⟩ : w ∈ range Φ := by rw [key.range]; exact hw
          exact Or.inl ⟨z, (h3 z).1 h, rfl⟩
      · exact Or.inr h
  refine ⟨⟨Φ '' {z | (z : Susp S) ∈ φ '' C₀} ∪ particleCones θ t₀, h4 ▸ hO.union (isOpen_particleCones θ t₀)⟩, rfl, fun z => ?_⟩
  show Φ z ∈ Φ '' {z | (z : Susp S) ∈ φ '' C₀} ∪ particleCones θ t₀ ↔ _
  rw [h4]
  exact ⟨fun h => (h3 z).1 (h.resolve_right (h2 z)), fun h => Or.inl ((h3 z).2 h)⟩

end Places

/-! ## 6. What the relation says -/

section Consequences

/-- On a particle structure there is no interaction. -/
theorem isInteraction_false {κ : ℝ} {N : Type*} [TopologicalSpace N] {A : SingularKStructure κ N} (h : A.IsParticleStructure) (z : N) : ¬ A.IsInteraction z := fun hz => by
  obtain ⟨hs, h1⟩ := SingularChartStructure.isInteraction_iff.1 hz
  obtain ⟨L, tL, C, Δ, h2, -⟩ := h z hs
  exact h1 ⟨hs, L, tL, C, Δ, h2⟩

variable {S : Type v} [TopologicalSpace S] {θ : ℝ} [hθ0 : Fact (0 < θ)] {N M' M'' : Type*} [TopologicalSpace N] [TopologicalSpace M'] [TopologicalSpace M''] {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)}
  {A' : SingularKStructure (-1) M'} {φ : OpenPartialHomeomorph M' (Susp S)} {A'' : SingularKStructure (-1) M''} {φ' : OpenPartialHomeomorph M'' (Susp S)}
  {B : LiftedSingularHSStructure S} {x : Susp S} {t₀ : ℝ} {Φ : offFutures B x → ParticleSpace θ} {Ψ : offCones B x φ → N} {Ψ' : offCones B x φ' → N}

/-- The point `p = ψ⁻¹(t₀, c)` is on a singular line of `N`. -/
theorem IsSurgery.mem_sing (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) : ψ.symm (t₀, apex) ∈ A₀.sing :=
  (h.iso.1 _ (ψ.map_target h.mem)).1 (by rw [ψ.right_inv h.mem]; exact mem_particle_sing_iff.2 (dist_self _))

/-- `Ψ` sends `p₀` to `p`. -/
theorem IsSurgery.map_vertex (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) (y : offCones B x φ) (hy : (y : M') = φ.symm x) : Ψ y = ψ.symm (t₀, apex) := by
  have h1 : (y : M') ∈ φ.source := hy ▸ φ.map_target h.mem'
  obtain ⟨h2, h3⟩ := h.reads y h1
  rw [h.key.vertex _ (show φ y = x by rw [hy]; exact φ.right_inv h.mem')] at h3
  rw [← h3, ψ.left_inv ((h.source_iff y).2 h1)]

theorem mem_offCones_of (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) {y : M'} (hy : y ∈ (φ.source ∩ φ ⁻¹' closedCones B)ᶜ) : y ∈ offCones B x φ := fun h =>
  hy ⟨h.1, compl_offFutures_subset hB hx h.2⟩

/-- **Off the closed cones the two spacetimes are isomorphic**, by an isomorphism of record that `Ψ` extends to the light cones. -/
theorem IsSurgery.exists_isIso (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) :
    ∃ Ξ : OpenPartialHomeomorph M' N, Ξ.source = (φ.source ∩ φ ⁻¹' closedCones B)ᶜ ∧ Ξ.target = (ψ.source ∩ ψ ⁻¹' closedParticleCones θ t₀)ᶜ ∧
      (∀ y : offCones B x φ, (y : M') ∈ (φ.source ∩ φ ⁻¹' closedCones B)ᶜ → Ξ y = Ψ y) ∧ A'.IsIso A₀ Ξ := by
  refine h.emb.exists_isIso h.closed'.isOpen_compl h.closed.isOpen_compl (fun y hy => mem_offCones_of hB hx hy) ?_ (fun z => not_congr ?_) ?_
  · rw [h.range]; exact compl_subset_compl.2 (inter_subset_inter_right _ (preimage_mono (particleCones_subset θ t₀)))
  · constructor
    · rintro ⟨h1, h2⟩
      have h3 := (h.source_iff z).1 h1
      obtain ⟨h4, h5⟩ := h.reads z h3
      rw [mem_preimage, h5, h.key.cone] at h2
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h4, h5⟩ := h.reads z h1
      exact ⟨(h.source_iff z).2 h1, by rw [mem_preimage, h5, h.key.cone]; exact h2⟩
  · have h1 : φ (φ.symm x) = x := φ.right_inv h.mem'
    obtain ⟨y, h2, h3⟩ := exists_mem_offCone (p₀ := φ.symm x) (φ := φ) (C₀ := ⟨φ.source, φ.open_source⟩) hA (h1.symm ▸ hx) (subset_refl _) (φ.map_target h.mem')
    exact ⟨y, fun h4 => h4.2 h3⟩

/-- **A spacetime obtained by a surgery on a spacetime without interaction has at most one interaction**, the point `p₀`. -/
theorem IsSurgery.eq_of_isInteraction (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) (h0 : ∀ z, ¬ A₀.IsInteraction z) {y : M'}
    (hy : A'.IsInteraction y) : y = φ.symm x := by
  obtain ⟨Ξ, h1, -, -, h4⟩ := h.exists_isIso hB hA hx
  obtain ⟨hs, hl⟩ := SingularChartStructure.isInteraction_iff.1 hy
  have h5 : y ∈ φ.source := by
    by_contra h5
    have h6 : y ∈ Ξ.source := by rw [h1]; exact fun h => h5 h.1
    refine h0 (Ξ y) (SingularChartStructure.isInteraction_iff.2 ⟨(h4.1 y h6).2 hs, ?_⟩)
    rintro ⟨-, L, tL, C, Δ, h7⟩
    exact hl ⟨hs, L, tL, C, Δ, h4.isSingLinePointVia_of h6 h7⟩
  have h6 := hy.map_mem_O hB h.iso' h5
  rw [← Susp.eq_of_mem_O h6 hx, φ.left_inv h5]

/-- Two isomorphisms of record between open sets which cover, and agree on the overlap, make an isometry. -/
theorem exists_isometry_of_two {κ : ℝ} {A₁ : SingularKStructure κ M'} {A₂ : SingularKStructure κ M''} {α β : OpenPartialHomeomorph M' M''} (hα : A₁.IsIso A₂ α) (hβ : A₁.IsIso A₂ β) (hs : ∀ y, y ∈ α.source ∨ y ∈ β.source) (ht : ∀ z, z ∈ α.target ∨ z ∈ β.target)
    (he : ∀ y ∈ α.source, y ∈ β.source → α y = β y) (hi : ∀ y ∈ α.source, α y ∈ β.target → y ∈ β.source) :
    ∃ H : M' ≃ₜ M'', A₁.IsIsometricEmbedding A₂ H ∧ (∀ y ∈ α.source, H y = α y) ∧ ∀ y ∈ β.source, H y = β y := by
  classical
  let f : M' → M'' := fun y => if y ∈ α.source then α y else β y
  have fα : ∀ y ∈ α.source, f y = α y := fun y hy => if_pos hy
  have fβ : ∀ y ∈ β.source, f y = β y := fun y hy => by
    by_cases h : y ∈ α.source
    · rw [fα y h, he y h hy]
    · exact if_neg h
  have hn : ∀ y, Filter.map f (𝓝 y) = 𝓝 (f y) := fun y => by
    rcases hs y with h | h
    · rw [fα y h, ← α.map_nhds_eq h]
      exact Filter.map_congr (mem_of_superset (α.open_source.mem_nhds h) fα)
    · rw [fβ y h, ← β.map_nhds_eq h]
      exact Filter.map_congr (mem_of_superset (β.open_source.mem_nhds h) fβ)
  have key : ∀ y ∈ α.source, ∀ y' ∈ β.source, f y = f y' → y = y' := fun y hy y' hy' h => by
    rw [fα y hy, fβ y' hy'] at h
    have h1 := hi y hy (h ▸ β.map_source hy')
    exact β.injOn h1 hy' ((he y hy h1).symm.trans h)
  have hinj : Function.Injective f := fun y y' h => by
    rcases hs y with h1 | h1 <;> rcases hs y' with h2 | h2
    · exact α.injOn h1 h2 (by rwa [fα y h1, fα y' h2] at h)
    · exact key y h1 y' h2 h
    · exact (key y' h2 y h1 h.symm).symm
    · exact β.injOn h1 h2 (by rwa [fβ y h1, fβ y' h2] at h)
  have hsur : Function.Surjective f := fun z => by
    rcases ht z with h | h
    · exact ⟨α.symm z, by rw [fα _ (α.map_target h), α.right_inv h]⟩
    · exact ⟨β.symm z, by rw [fβ _ (β.map_target h), β.right_inv h]⟩
  have hc : Continuous f := continuous_iff_continuousAt.2 fun y => (hn y).le
  have ho : IsOpenMap f := IsOpenMap.of_nhds_le fun y => (hn y).ge
  let H : M' ≃ₜ M'' := (Equiv.ofBijective f ⟨hinj, hsur⟩).toHomeomorphOfContinuousOpen hc ho
  have hH : ∀ y, H y = f y := fun _ => rfl
  refine ⟨H, ⟨H.toOpenPartialHomeomorph, rfl, rfl, fun y _ => ?_, fun y _ hy e he' hye e' he'' hye' => ?_⟩, fun y hy => fα y hy, fun y hy => fβ y hy⟩
  · show f y ∈ A₂.sing ↔ _
    rcases hs y with h | h
    · rw [fα y h]; exact hα.1 y h
    · rw [fβ y h]; exact hβ.1 y h
  · change f y ∈ e'.source at hye'
    show ∃ g : kGroup κ 2, ∀ᶠ y' in 𝓝 y, e' (f y') = g • e y'
    rcases hs y with h | h
    · rw [fα y h] at hye'
      obtain ⟨g, hg⟩ := hα.2 y h hy e he' hye e' he'' hye'
      exact ⟨g, by filter_upwards [hg, α.open_source.mem_nhds h] with y' h1 h2; rw [fα y' h2]; exact h1⟩
    · rw [fβ y h] at hye'
      obtain ⟨g, hg⟩ := hβ.2 y h hy e he' hye e' he'' hye'
      exact ⟨g, by filter_upwards [hg, β.open_source.mem_nhds h] with y' h1 h2; rw [fβ y' h2]; exact h1⟩

/-- **The surgery determines its result**: two spacetimes obtained from the same `N`, at the same `C`, with the same `Φ` and with the same open part `φ(C₀)` of `e(Σ)`, are isometric, by an isometry that is the identity on `C₀` and off the cones. -/
theorem IsSurgery.unique (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) (h' : IsSurgery A₀ ψ A'' φ' B x t₀ Φ Ψ') (ht : φ.target = φ'.target) :
    ∃ H : M' ≃ₜ M'', A'.IsIsometricEmbedding A'' H ∧ (∀ y ∈ φ.source, H y ∈ φ'.source ∧ φ' (H y) = φ y) ∧ ∀ (y : offCones B x φ) (y' : offCones B x φ'), H y = y' → Ψ y = Ψ' y' := by
  obtain ⟨Ξ, s1, s2, s3, s4⟩ := h.exists_isIso hB hA hx
  obtain ⟨Ξ', r1, r2, r3, r4⟩ := h'.exists_isIso hB hA hx
  have hα : ∀ y, y ∈ (φ.trans φ'.symm).source ↔ y ∈ φ.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source, φ'.symm_source, ← ht]; exact ⟨fun h => h.1, fun h => ⟨h, φ.map_source h⟩⟩
  have hαt : ∀ y, y ∈ (φ.trans φ'.symm).target ↔ y ∈ φ'.source := fun y => by
    rw [OpenPartialHomeomorph.trans_target, φ'.symm_target, mem_inter_iff, mem_preimage, φ'.symm_symm, ht]; exact ⟨fun h => h.1, fun h => ⟨h, φ'.map_source h⟩⟩
  have hβ : ∀ y, y ∈ (Ξ.trans Ξ'.symm).source ↔ y ∈ Ξ.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source, Ξ'.symm_source, r2, ← s2]; exact ⟨fun h => h.1, fun h => ⟨h, Ξ.map_source h⟩⟩
  have hβt : ∀ y, y ∈ (Ξ.trans Ξ'.symm).target ↔ y ∈ Ξ'.source := fun y => by
    rw [OpenPartialHomeomorph.trans_target, Ξ'.symm_target, mem_inter_iff, mem_preimage, Ξ'.symm_symm, s2, ← r2]; exact ⟨fun h => h.1, fun h => ⟨h, Ξ'.map_source h⟩⟩
  have hαφ : ∀ y ∈ φ.source, (φ.trans φ'.symm) y ∈ φ'.source ∧ φ' ((φ.trans φ'.symm) y) = φ y := fun y hy => by
    have h1 : φ y ∈ φ'.target := ht ▸ φ.map_source hy
    exact ⟨φ'.map_target h1, φ'.right_inv h1⟩
  have hβΞ : ∀ y ∈ Ξ.source, (Ξ.trans Ξ'.symm) y ∈ Ξ'.source ∧ Ξ' ((Ξ.trans Ξ'.symm) y) = Ξ y := fun y hy => by
    have h1 : Ξ y ∈ Ξ'.target := by rw [r2, ← s2]; exact Ξ.map_source hy
    exact ⟨Ξ'.map_target h1, Ξ'.right_inv h1⟩
  -- a point of `C₀` off the cones and the corresponding point have the same image in `N`
  have hread : ∀ (y : offCones B x φ) (y' : offCones B x φ'), (y : M') ∈ φ.source → (y' : M'') ∈ φ'.source → φ' y' = φ y → Ψ y = Ψ' y' := fun y y' hy hy' e => by
    obtain ⟨a1, a2⟩ := h.reads y hy
    obtain ⟨b1, b2⟩ := h'.reads y' hy'
    refine ψ.injOn ((h.source_iff y).2 hy) ((h'.source_iff y').2 hy') (a2.trans (Eq.trans ?_ b2.symm))
    exact congrArg Φ (Subtype.ext e.symm)
  obtain ⟨H, H1, H2, H3⟩ := exists_isometry_of_two (h.iso'.trans h'.iso'.symm) (s4.trans r4.symm)
    (fun y => by
      rw [hα, hβ, s1]
      by_cases hy : y ∈ φ.source
      · exact Or.inl hy
      · exact Or.inr fun h => hy h.1)
    (fun y => by
      rw [hαt, hβt, r1]
      by_cases hy : y ∈ φ'.source
      · exact Or.inl hy
      · exact Or.inr fun h => hy h.1)
    (fun y hy1 hy2 => by
      have k1 := (hα y).1 hy1
      have k2 := (hβ y).1 hy2
      obtain ⟨k3, k4⟩ := hαφ y k1
      have k5 : (φ.trans φ'.symm) y ∈ Ξ'.source := by
        rw [r1]; rintro ⟨-, h2⟩
        rw [s1] at k2
        exact k2 ⟨k1, by rw [mem_preimage, k4] at h2; exact h2⟩
      have o1 := mem_offCones_of hB hx (s1 ▸ k2)
      have o2 := mem_offCones_of hB hx (r1 ▸ k5)
      have k6 := hread ⟨y, o1⟩ ⟨_, o2⟩ k1 k3 k4
      rw [← s3 ⟨y, o1⟩ (s1 ▸ k2), ← r3 ⟨_, o2⟩ (r1 ▸ k5)] at k6
      obtain ⟨k7, k8⟩ := hβΞ y k2
      exact Ξ'.injOn k5 k7 (k6.symm.trans k8.symm))
    (fun y hy1 hy2 => by
      have k1 := (hα y).1 hy1
      have k2 := (hβt _).1 hy2
      obtain ⟨k3, k4⟩ := hαφ y k1
      rw [hβ, s1]
      rintro ⟨-, h2⟩
      rw [r1] at k2
      exact k2 ⟨k3, by rw [mem_preimage, k4]; exact h2⟩)
  have H4 : ∀ y ∈ φ.source, H y ∈ φ'.source ∧ φ' (H y) = φ y := fun y hy => by rw [H2 y ((hα y).2 hy)]; exact hαφ y hy
  refine ⟨H, H1, H4, fun y y' e => ?_⟩
  by_cases hy : (y : M') ∈ φ.source
  · obtain ⟨h1, h2⟩ := H4 y hy
    rw [e] at h1 h2
    exact hread y y' hy h1 h2
  · have k1 : (y : M') ∈ Ξ.source := by rw [s1]; exact fun h => hy h.1
    obtain ⟨k2, k3⟩ := hβΞ y k1
    rw [← H3 y ((hβ y).2 k1), e] at k2 k3
    rw [← s3 y (s1 ▸ k1), ← r3 y' (r1 ▸ k2), k3]

end Consequences

/-! ## 7. `bbsprop:example` -/

section Statement

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ}

/-- **« `Σ` is a HS-surface as in Lemma `surgery-key` »** (l.3068–3069): a causally regular HS-sphere containing only elliptic singularities, whose circle of photons `C₊` carries an elliptic structure of angle `θ`. These are the hypotheses of `GX.SurgeryKey.surgery_key`. -/
structure IsKeySphere (A : SingularHSStructure S) (θ : ℝ) : Prop where
  regular : IsRegularSphere A
  angle : ∃ (T Hm Hp Cm Cp : Set S) (f : GTilde), Thierry.RegularPicture A T Hm Hp Cm Cp ∧ HasHolonomy A Cp f ∧ (GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) ∧ GTilde.angle f = θ

/-- **The converse of the surgery** (l.3062–3071), for the relation `IsSurgery`; the slab `S × ℝ` of the printed definition (l.3053–3059) is not in the conclusion. `M̂` is a spacetime with conical singularities containing only one interaction `p₀` between particles; `φ` is an isometry of a neighbourhood of `p₀` onto an open subset of `e(Σ)`, `Σ` as in the key lemma, of angle `θ`. Then `φ p₀` is the vertex, `θ > 0`, there are embeddings `Φ` as in the key lemma, and for each of them:
(1) for all open `C₀ ⊆ M'` of `M̂`, `p₀ ∈ C₀ ⊆ φ.source`, such that the closed cones of `p₀` in `C₀` are closed in `M'`, there is an open `C ⊆ 𝒫_θ` that corresponds to `C₀` by `Φ`, and for every such `C` there is a singular AdS spacetime `M⁰` without interaction, containing an open set isometric to `C`, from which **`M'` is obtained by the surgery that replaces `C` by `C₀`** (`IsSurgery`);
(2) such `C₀` and `M'` exist, `C₀` in any neighbourhood `N` of `p₀` and `M'` containing `M̂ ∖ N`;
(3) if `closure C₀ ⊆ φ.source` and the closed caps of `C₀`, where its frontier meets the closed cones of `p₀`, are in the frontier of `M'` (l.3084–3085, where they are the open caps), then the condition of (1) holds. -/
theorem example_surgery (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp₀ : p₀ ∈ φ.source) :
    φ p₀ ∈ (Susp.O : Set (Susp S)) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ t₀ : ℝ, (∃ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ) ∧ ∀ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ →
        (∀ (C₀ M' : Opens M) (hp : p₀ ∈ C₀) (hCM : C₀ ≤ M'), (C₀ : Set M) ⊆ φ.source → ConesClosed φ B C₀ M' →
          (∃ V : Opens (ParticleSpace θ), ∀ z, Φ z ∈ V ↔ (z : Susp S) ∈ φ '' C₀) ∧
          ∀ V : Opens (ParticleSpace θ), (∀ z, Φ z ∈ V ↔ (z : Susp S) ∈ φ '' C₀) →
            ∃ (N : Type u) (_ : TopologicalSpace N) (A₀ : SingularKStructure (-1) N), IsSingularAdSSpacetime N A₀ ∧ A₀.IsParticleStructure ∧ (∀ z, ¬ A₀.IsInteraction z) ∧
              ∃ (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (Ψ : offCones B (φ p₀) (localChart φ C₀ M' ⟨p₀, hCM hp⟩) → N), ψ.target = V ∧
                IsSurgery A₀ ψ (𝓐.restrictOpens M') (localChart φ C₀ M' ⟨p₀, hCM hp⟩) B (φ p₀) t₀ Φ Ψ) ∧
        (∀ N ∈ 𝓝 p₀, ∃ C₀ M' : Opens M, p₀ ∈ C₀ ∧ C₀ ≤ M' ∧ (C₀ : Set M) ⊆ φ.source ∧ ConesClosed φ B C₀ M' ∧ (C₀ : Set M) ⊆ N ∧ Nᶜ ⊆ (M' : Set M)) ∧
        ∀ C₀ M' : Opens M, closure (C₀ : Set M) ⊆ φ.source → frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ⊆ frontier (M' : Set M) → ConesClosed φ B C₀ M' := by
  have hA := hS.regular
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he, hθ⟩ := hS.angle
  have hx := h.interaction.map_mem_O hB hφ hp₀
  haveI := h.spacetime.1.t2Space
  obtain ⟨h0, -⟩ := iso_suspension hA hP hf he hθ
  haveI : Fact (0 < θ) := ⟨h0⟩
  refine ⟨hx, h0, fun t₀ => ⟨exists_keyEmbedding hB hA hP hf he hθ hx t₀, fun Φ key => ⟨fun C₀ M' hp hCM hCφ hcl => ⟨?_, fun V hV => ?_⟩, fun N hN => ?_, fun C₀ M' h1 h2 => conesClosed_of_caps hA h1 h2⟩⟩⟩
  · obtain ⟨V, -, hV⟩ := exists_open_piece key hCφ
    exact ⟨V, hV⟩
  · obtain ⟨N, tN, A₀, h1, h2, h3⟩ := exists_surgery h.spacetime h.particles hB hA hφ hx key hp hCM hCφ hcl hV
    exact ⟨N, tN, A₀, h1, h2, isInteraction_false h2, h3⟩
  · obtain ⟨C₀, M', ⟨h1, h2, h3, h4⟩, h5, -, h6, -⟩ := exists_place hB hA hp₀ hx hN
    exact ⟨C₀, M', h1, h2, subset_closure.trans h6, h5, h3, h4⟩

end Statement

/-! ## 8. Instances: `e(Σ)` with three singular lines or more through the vertex -/

section Instances

open LeafExtended (declareAt declareAt_sing mem_atlas_declareAt)

/-- **If three singular lines or more pass through the vertex of `e(Σ)`, the vertex is an interaction**, every `κ`. -/
theorem isInteraction_vertex_of_three {S : Type v} [TopologicalSpace S] {B : LiftedSingularHSStructure S} (κ : ℝ) {a₁ a₂ a₃ : S} (h₁ : a₁ ∈ B.sing) (h₂ : a₂ ∈ B.sing) (h₃ : a₃ ∈ B.sing) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) : (B.kSuspStructure κ).IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff]
  refine ⟨Or.inl hx, ?_⟩
  rintro ⟨-, L, _, C, Δ, φ, hxφ, hO, hφ⟩
  haveI := C.nonempty
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  obtain ⟨ε, hε, hball⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 (φ.open_source.mem_nhds hxφ)
  obtain ⟨R, hR0, hR⟩ := exists_between hε
  have hsrc : ∀ a : S, ∀ r ∈ Icc (0 : ℝ≥0) R, Susp.mk (a, r) ∈ φ.source := fun a r hr => hball (show r < ε from hr.2.trans_lt hR)
  -- the abscissa on the line, along the ray over `a`
  let g : S → ℝ≥0 → ℝ := fun a r => pageA (φ (Susp.mk (a, r)))
  have hg0 : ∀ a, g a 0 = 0 := fun a => pageA_of_mem_O (by rw [Susp.eq_of_mem_O (show Susp.mk (a, 0) ∈ (Susp.O : Set (Susp S)) from rfl) hx]; exact hO)
  have hgc : ∀ a, ContinuousOn (g a) (Icc 0 R) := fun a =>
    continuous_pageA.comp_continuousOn (φ.continuousOn.comp (Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)).continuousOn fun r hr => hsrc a r hr)
  have hsing : ∀ a ∈ B.sing, ∀ r ∈ Icc (0 : ℝ≥0) R, φ (Susp.mk (a, r)) = singLine L (g a r) := fun a ha r hr => by
    have h1 : φ (Susp.mk (a, r)) ∈ (Δ.liftedSusp.kSuspStructure κ).sing := (hφ.1 _ (hsrc a r hr)).2 (Or.inr ⟨(a, r), ⟨ha, trivial⟩, rfl⟩)
    rw [Δ.kSuspStructure_sing_eq κ] at h1
    obtain ⟨s, hs⟩ := h1
    show _ = singLine L (pageA (φ (Susp.mk (a, r))))
    rw [← hs, pageA_singLine]
  have hinj : ∀ a ∈ B.sing, ∀ b ∈ B.sing, ∀ r ∈ Icc (0 : ℝ≥0) R, ∀ r' ∈ Icc (0 : ℝ≥0) R, g a r = g b r' → Susp.mk (a, r) = Susp.mk (b, r') := fun a ha b hb r hr r' hr' h =>
    φ.injOn (hsrc a r hr) (hsrc b r' hr') (by rw [hsing a ha r hr, hsing b hb r' hr', h])
  have hRm : R ∈ Icc (0 : ℝ≥0) R := ⟨zero_le, le_rfl⟩
  have h0m : (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) R := ⟨le_rfl, zero_le⟩
  have hgR : ∀ a ∈ B.sing, g a R ≠ 0 := fun a ha h => by
    have h1 := hinj a ha a ha R hRm 0 h0m (h.trans (hg0 a).symm)
    exact hR0.ne' (congrArg Prod.snd (Susp.eq_of_mk_eq_of_pos h1 hR0))
  -- two rays on the same side of the vertex meet
  have key : ∀ a ∈ B.sing, ∀ b ∈ B.sing, ∀ m : ℝ, m ≠ 0 → m ∈ uIcc 0 (g a R) → m ∈ uIcc 0 (g b R) → a = b := fun a ha b hb m hm h1 h2 => by
    have hcov : ∀ c, uIcc 0 (g c R) ⊆ g c '' Icc 0 R := fun c => by
      have := intermediate_value_uIcc (a := (0 : ℝ≥0)) (b := R) (f := g c) (by rw [uIcc_of_le hR0.le]; exact hgc c)
      rwa [uIcc_of_le hR0.le, hg0 c] at this
    obtain ⟨r, hr, e1⟩ := hcov a h1
    obtain ⟨r', hr', e2⟩ := hcov b h2
    have hr0 : 0 < r := pos_iff_ne_zero.2 fun h => hm (by rw [← e1, h, hg0])
    exact congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos (hinj a ha b hb r hr r' hr' (e1.trans e2.symm)) hr0)
  have hside : ∀ a ∈ B.sing, ∀ b ∈ B.sing, (0 < g a R ↔ 0 < g b R) → a = b := fun a ha b hb h => by
    rcases lt_or_gt_of_ne (hgR a ha) with h1 | h1
    · have h2 : g b R < 0 := lt_of_le_of_ne (not_lt.1 fun h2 => h1.not_gt (h.2 h2)) (hgR b hb)
      refine key a ha b hb (max (g a R) (g b R)) (max_lt h1 h2).ne ?_ ?_
      · rw [uIcc_of_ge h1.le]; exact ⟨le_max_left _ _, (max_lt h1 h2).le⟩
      · rw [uIcc_of_ge h2.le]; exact ⟨le_max_right _ _, (max_lt h1 h2).le⟩
    · have h2 := h.1 h1
      refine key a ha b hb (min (g a R) (g b R)) (lt_min h1 h2).ne' ?_ ?_
      · rw [uIcc_of_le h1.le]; exact ⟨(lt_min h1 h2).le, min_le_left _ _⟩
      · rw [uIcc_of_le h2.le]; exact ⟨(lt_min h1 h2).le, min_le_right _ _⟩
  by_cases c1 : 0 < g a₁ R <;> by_cases c2 : 0 < g a₂ R <;> by_cases c3 : 0 < g a₃ R <;>
    first
    | exact h12 (hside _ h₁ _ h₂ (by tauto))
    | exact h13 (hside _ h₁ _ h₃ (by tauto))
    | exact h23 (hside _ h₂ _ h₃ (by tauto))

/-- **`e(Σ)` is a spacetime with one interaction**, if `Σ` is a causally regular HS-sphere with elliptic singularities only and its vertex is an interaction. -/
theorem isOneInteractionSpacetime_susp {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) {x : Susp S} (hI : (B.kSuspStructure (-1)).IsInteraction x) (hx : x ∈ (Susp.O : Set (Susp S))) :
    IsOneInteractionSpacetime (B.kSuspStructure (-1)) x := by
  refine ⟨LiftedSingularHSStructure.isSingularKSpacetime (-1) hB hA.sphere.some, hI, fun z hz hzx => ?_⟩
  have hr := Susp.notMem_O_iff.1 fun h => hzx (Susp.eq_of_mem_O h hx)
  have hσ : z.dir ∈ B.sing := (LiftedSingularHSStructure.mem_kSuspSing_iff_dir hr).1 hz
  obtain ⟨L, tL, C, Δ, h1, h2⟩ := BigBangFuture.exists_ray_link hB (-1) hσ
  obtain ⟨b, hb⟩ := hA.timelike _ hσ
  exact ⟨L, tL, C, Δ, h2 z (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩), minkQ_lt_zero_of_mem_hypPiece ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 hb).2 L tL C h1)⟩

variable {S : Type u} [TopologicalSpace S] [T1Space S] {A : SingularHSStructure S} {σ : S} {θ : ℝ}

/-- The oriented leaves do not change when a regular point which is not a de Sitter point is declared singular. -/
theorem isoFutLeafRel_declareAt (hσ : σ ∉ A.regDeSitter) {ε : ℝ} (hε : ε ^ 2 = 1) : (declareAt A σ).IsoFutLeafRel ε = A.IsoFutLeafRel ε := by
  have key : (declareAt A σ).IsoFutArc ε = A.IsoFutArc ε := by
    funext y z
    refine propext ⟨?_, ?_⟩
    · rintro ⟨e, he, hd, c, a, b, hab, hc, h1, h2, h3, h4⟩
      obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he
      refine ⟨e₀, he₀, by rwa [← hee], c, a, b, hab, hc, h1, h2, fun t ht => ?_, fun t ht t' ht' h => ?_⟩
      · obtain ⟨h5, h6⟩ := h3 t ht
        rw [hes] at h5; rw [hee, hee] at h6
        exact ⟨h5.1, h6⟩
      · rw [← hee, ← hee]; exact h4 t ht t' ht' h
    · rintro ⟨e₀, he₀, hd, c, a, b, hab, hc, h1, h2, h3, h4⟩
      refine ⟨_, ⟨e₀, he₀, rfl⟩, hd, c, a, b, hab, hc, h1, h2, fun t ht => ?_, h4⟩
      obtain ⟨h5, h6⟩ := h3 t ht
      refine ⟨?_, h6⟩
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact ⟨h5, fun h => hσ (h ▸ ⟨e₀, he₀, h5, isoLeaf_subset_deSitter hε hd h6⟩)⟩
  rw [SingularHSStructure.IsoFutLeafRel, SingularHSStructure.IsoFutLeafRel, key]

/-- A lifted holonomy of the future circle from the side of `T` is kept. -/
theorem hasSideHolonomy_declareAt (hσ : σ ∉ A.regDeSitter) {T Z : Set S} {f : GTilde} (h : HasSideHolonomy A T Z true f) : HasSideHolonomy (declareAt A σ) T Z true f := by
  obtain ⟨E, D, hP, hD, hf⟩ := h
  refine ⟨E, D, ⟨hP.cover, hP.cont, fun η hη a p hp hE e he hpe => ?_⟩, hD, hf⟩
  obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he
  have hR := isoFutLeafRel_declareAt hσ hη
  have hE' : LeafEndsRegular.FutureEnd A η p (E a) := by
    have : LeafEndsRegular.ConvergesTo ((declareAt A σ).IsoFutLeafRel η) p (E a : S) := hE
    rw [hR] at this; exact this
  obtain ⟨G, hG⟩ := hP.reads η hη a p hp hE' e₀ he₀ (by rw [hes] at hpe; exact hpe.1)
  refine ⟨G, hG.mono fun w h1 h2 h3 => ?_⟩
  rw [hee]
  refine h1 h2 ?_
  have : LeafEndsRegular.ConvergesTo ((declareAt A σ).IsoFutLeafRel η) w.1 (E w.2 : S) := h3
  rw [hR] at this; exact this

/-- **A regular point of the hyperbolic part may be declared singular**: the hypotheses of the key lemma are kept, with the same angle. -/
theorem IsKeySphere.declareAt (h : IsKeySphere A θ) (hσ : σ ∉ A.sing) {b : Bool} (hσP : σ ∈ A.hypPart b) : IsKeySphere (declareAt A σ) θ := by
  have hA := h.regular
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  haveI := hA.surface.1.t2Space
  obtain ⟨p1, p2, p3⟩ := HyphypTachyon.parts_declareAt (A := A) hσ
  have hds : (LeafExtended.declareAt A σ).dsRegions = A.dsRegions := by rw [SingularHSStructure.dsRegions, SingularHSStructure.dsRegions, p2]
  have hhy : ∀ c, (LeafExtended.declareAt A σ).hypRegions c = A.hypRegions c := fun c => by rw [SingularHSStructure.hypRegions, SingularHSStructure.hypRegions, p1]
  obtain ⟨e, he, hxe⟩ := A.exists_chart hσ
  have hl := HypDegreeZero.isApexLink_declareAt he hxe
  have hpt : e σ ∈ HS.piece 2 (hypPiece b) := by
    rcases hσP with ⟨e₁, he₁, h1, h2⟩ | h1
    · obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₁ he₁ e he) h1 hxe
      rw [hg.self_of_nhds, HS.mem_piece_iff_region, HS.region_smul]; exact HS.mem_piece_iff_region.1 h2
    · exact absurd (A.singPiece_subset_sing _ h1) hσ
  have hlQ := minkQ_lt_zero_of_mem_hypPiece hpt
  have hne : ∀ y ∈ A.sing, y ≠ σ := fun y hy h => hσ (h ▸ hy)
  have hsing : ∀ y ∈ (LeafExtended.declareAt A σ).sing, y ≠ σ → y ∈ A.sing := fun y hy hyx => (show y ∈ A.sing ∪ {σ} from hy).resolve_right hyx
  have hσd : σ ∉ A.regDeSitter := fun h1 => Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) hσP (Or.inl h1)
  have hreg : IsRegularSphere (LeafExtended.declareAt A σ) := by
    refine ⟨⟨hA.surface.1, ?_, fun y hy => ?_⟩, ⟨fun y hy => ?_, ?_⟩, hA.sphere, ?_, fun y hy => ?_⟩
    · have hf : (LeafExtended.declareAt A σ).sing.Finite := (LeafEndsGeneral.finite_sing hA.surface).union (finite_singleton σ)
      haveI := hf.to_subtype
      infer_instance
    · by_cases hyx : y = σ
      · subst hyx
        obtain ⟨Δ, φ, h1, h2, -⟩ := hl
        exact ⟨_, inferInstance, _, Δ, φ, h1, h2⟩
      · obtain ⟨L, _, K, hK⟩ := hA.surface.hasApexLinks y (hsing y hy hyx)
        obtain ⟨Δ, φ, h1, h2, -⟩ := (HyphypTachyon.isApexLink_declareAt_iff hyx).2 hK
        exact ⟨L, inferInstance, K, Δ, φ, h1, h2⟩
    · rintro ⟨L, _, K, hK, hd⟩
      by_cases hyx : y = σ
      · subst hyx
        obtain ⟨c, hc⟩ := GammaLinkCircle.exists_linkType_eq_timelike (C := GammaLinkCircle.regular (e y)) hlQ
        rw [hl.linkType_eq hK, hc] at hd
        simp [LinkType.IsHighDegree] at hd
      · exact hA.causal.1 y (hsing y hy hyx) ⟨L, inferInstance, K, (HyphypTachyon.isApexLink_declareAt_iff hyx).1 hK, hd⟩
    · rintro ⟨γ, ⟨hγ, h⟩, h'⟩
      refine hA.causal.2 ⟨γ, ⟨hγ, fun s => ?_⟩, h'⟩
      obtain ⟨e, he, δ, hδ, h1⟩ := h s
      obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he
      refine ⟨e₀, he₀, δ, hδ, fun s₁ h₁ => ⟨?_, fun s₂ h₂ h12 => ?_⟩⟩
      · have := (h1 s₁ h₁).1
        rw [hes] at this; exact this.1
      · rw [← hee, ← hee]; exact (h1 s₁ h₁).2 s₂ h₂ h12
    · obtain ⟨T, Hm, Hp, k1, k2, k3, k4⟩ := hA.regular
      exact ⟨T, Hm, Hp, by rw [hds, k1], by rw [hhy, k2], by rw [hhy, k3], k4⟩
    · by_cases hyx : y = σ
      · subst hyx
        exact ⟨b, _, inferInstance, _, hl, hpt⟩
      · obtain ⟨c, L, _, K, hK, hK'⟩ := hA.timelike y (hsing y hy hyx)
        exact ⟨c, L, inferInstance, K, (HyphypTachyon.isApexLink_declareAt_iff hyx).2 hK, hK'⟩
  refine ⟨hreg, ?_⟩
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he', hθ⟩ := h.angle
  obtain ⟨T', Hm', Hp', Cm', Cp', hP'⟩ := hreg.exists_picture
  have e1 : T' = T := singleton_injective (by rw [← hP'.ds, ← hP.ds, hds])
  have e2 : Hp' = Hp := singleton_injective (by rw [← hP'.future, ← hP.future, hhy])
  have e3 : Cp' = Cp := by rw [← hP'.frontier_future, ← hP.frontier_future, e2]
  obtain ⟨-, a2, a3, a4⟩ := hA.annulus hP
  obtain ⟨-, b2, b3, b4⟩ := hreg.annulus hP'
  have hns : ∀ z ∈ Cp, z ∉ A.sing := fun z hz hs => (a3 ▸ (⟨a4 ▸ Or.inr hz, hs⟩ : z ∈ closure T ∩ A.sing) : z ∈ (∅ : Set S))
  have hns' : ∀ z ∈ Cp', z ∉ (LeafExtended.declareAt A σ).sing := fun z hz hs => (b3 ▸ (⟨b4 ▸ Or.inr hz, hs⟩ : z ∈ closure T' ∩ (LeafExtended.declareAt A σ).sing) : z ∈ (∅ : Set S))
  refine ⟨T', Hm', Hp', Cm', Cp', f, hP', (hasSideHolonomy_iff_hasHolonomy b2 hns').1 ?_, he', hθ⟩
  rw [e1, e3]
  exact hasSideHolonomy_declareAt hσd ((hasSideHolonomy_iff_hasHolonomy a2 hns).2 hf)

/-- **All the hypotheses of `example_surgery` at once, three singular lines through the interaction**, for every `θ > 0`. `Σ` is the suspension of a circle of cone angle `θ` over a point of `ℍ²₊`, with a third point, of its future hyperbolic part, declared singular (cone angle `2π`, DEC-252 (d)); `M̂ = e(Σ)`, homeomorphic to `ℝ³`, and `φ` is the identity. -/
theorem instance_three_lines {θ : ℝ} (hθ : 0 < θ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (x : Susp S), IsLiftedSingularHSSurface S B ∧ IsKeySphere B.toSingular θ ∧ (∃ a₁ ∈ B.sing, ∃ a₂ ∈ B.sing, ∃ a₃ ∈ B.sing, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧
      IsOneInteractionSpacetime (B.kSuspStructure (-1)) x ∧ (B.kSuspStructure (-1)).IsIso (B.kSuspStructure (-1)) (OpenPartialHomeomorph.refl (Susp S)) ∧ x ∈ (OpenPartialHomeomorph.refl (Susp S)).source ∧
      Nonempty (Susp S ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨L, _, C, Δ, -, -, hA, hs, ⟨T, Hm, Hp, Cm, Cp, hP, hf⟩, he, hang, -⟩ := instance_elliptic_circle hθ HS.pole_mem_hypPlus
  haveI := C.nonempty
  haveI : T2Space (BiSusp L) := hA.surface.1.t2Space
  have hK : IsKeySphere Δ.suspStructure θ := ⟨hA, T, Hm, Hp, Cm, Cp, _, hP, hf, he, hang⟩
  -- a regular point of the future hyperbolic region
  have hHp : Hp ∈ Δ.suspStructure.hypRegions true := by rw [hP.future]; rfl
  have hne : Hp.Nonempty := by obtain ⟨p, hp, rfl⟩ := hHp; exact ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨σ, hσH, hσ⟩ := (BiSusp.dense_compl_poles (S := L)).inter_open_nonempty Hp (hA.surface.isOpen_of_mem_hypRegions hHp) hne
  have hσs : σ ∉ Δ.suspStructure.sing := by rw [hs]; exact hσ
  have hσP : σ ∈ Δ.suspStructure.hypPart true := by obtain ⟨p, -, rfl⟩ := hHp; exact connectedComponentIn_subset _ _ hσH
  have hK' := hK.declareAt hσs hσP
  haveI : CompactSpace (BiSusp L) := hA.sphere.some.symm.compactSpace
  obtain ⟨B, hBA, hB⟩ := hK'.regular.surface.exists_lifted
  have hsB : B.sing = BiSusp.poles L ∪ {σ} := by
    have : B.toSingular.sing = Δ.suspStructure.sing ∪ {σ} := by rw [hBA]; rfl
    rw [← hs]; exact this
  have hN : BiSusp.north L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inl rfl
  have hS : BiSusp.south L ∈ BiSusp.poles L := by rw [BiSusp.poles_eq]; exact Or.inr rfl
  have a1 : BiSusp.north L ∈ B.sing := hsB ▸ Or.inl hN
  have a2 : BiSusp.south L ∈ B.sing := hsB ▸ Or.inl hS
  have a3 : σ ∈ B.sing := hsB ▸ Or.inr rfl
  have b1 : BiSusp.north L ≠ σ := fun h => hσ (h ▸ hN)
  have b2 : BiSusp.south L ≠ σ := fun h => hσ (h ▸ hS)
  have hx : Susp.mk (σ, 0) ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  exact ⟨BiSusp L, inferInstance, B, Susp.mk (σ, 0), hB, hBA ▸ hK', ⟨_, a1, _, a2, _, a3, BiSusp.north_ne_south, b1, b2⟩,
    isOneInteractionSpacetime_susp hB (hBA ▸ hK'.regular) (isInteraction_vertex_of_three (-1) a1 a2 a3 BiSusp.north_ne_south b1 b2 hx) hx, SingularChartStructure.isIso_refl _, trivial, ⟨suspHomeoR3 hA.sphere.some⟩⟩

end Instances

end GX.SurgeryExample
