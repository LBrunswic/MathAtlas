import GX.BBS.ThreeLinesCCC
import GX.BBS.PhotonPairHole

/-!
# Two light-like particles, a black hole and a closed time-like curve: a singular AdS spacetime with two light-like lines and a future BTZ-like line, all causal, that extends the collision beyond a part of the BTZ-like line

Research target `T-bbs-photon-pair-hole` (`roadmap/roadmap.toml`), second part; `papers/bbs/NOTES-3+1.md` N76 § 3. **No label is marked**, no row of the ledger closes. 0 `sorry`, standard axioms only.

> In our terminology, these spacetimes contains three singularities: a pair of light-like or time-like positive singular lines, and a BTZ-like future singularity. These examples shows that even if all the singular lines are causal, in the sense of Definition \ref{def:Hcausal}, a singular spacetime may exhibit big CCC due to a more global phenomenon. (`colI_v1.tex` l.1399–1402)

This is `GX.BTZExtension.three_lines` (`GX.BBS.ThreeLinesCCC`, two massive particles) for the light-like pair of `GX.BBS.PhotonPairHole`.

## The spacetime

`e(Σ)`, `Σ` the double of a triangle with `v₀ ∈ dS²`, `v₁, v₂` past light-like, `⟨v₀, v₁⟩, ⟨v₀, v₂⟩ > 0`, is the collision of `PhotonTriangle.collision`: an interaction `x`, two light-like lines in `J⁻(x)`, a future BTZ-like line, no closed causal curve in the regular part.

* **What is taken away**: `cut = {[v₀, r] : r ≥ 1}`, a part of the BTZ-like line. **What embeds**: all the rest, `kept`; so the interaction, the two light-like lines whole, the part `r < 1` of the BTZ-like line, and `J⁻(x)`.
* **What is added**: near `[v₀, 2]`, off the line, `e(Σ)` is the static BTZ black hole `E/⟨γ₀⟩`, `E = {t > |y₂|}` in the quadric `X₋₁`, `γ₀` a boost of the plane `(t, y₂)`. A piece of `{t > y₂}/⟨γ₀⟩` is glued along the part that both contain. It goes beyond the horizon `t + y₂ = 0`, where the orbits of `γ₀` are time-like.
* **Which curve is closed**: an orbit of the one-parameter group of `γ₀` in the added piece (`GX.BTZExtension.Dom.loop`). The statement says: time-like, closed, not constant, off the image of `kept` and the singular set, in the future of a regular point of that image.

## Main declarations (namespace `GX.PhotonPair`)

* **`PhotonTriangle.three_lines`**, for every triangle: there is a lifted structure `B` of `Σ`, and for every one there are `N`, `i : kept → N`, a point `p` and `ℓ : Fin 3 → Set N` with **`IsThreeLines`**: `N` a connected singular AdS spacetime, `i` an isometric embedding; the singular set is the interaction `p` and three disjoint singular lines, and every singular line is in one of them;
  `ℓ 1`, `ℓ 2` light-like of degree `2`, `ℓ 0` future BTZ-like, the three causal (`IsCausalLine`, a condition on the link, below); no closed causal curve without singular point stays in `i(kept)`; a closed time-like curve off `i(kept)`. For the same `B`, `IsCollision`, and `J⁻(x) ⊆ kept` (`causalPast_subset_kept`).
* **« Causal »** is the word of `bbsdef:Hcausal`, not the character of the line: the suspension `𝔢(L)` of the link `L` has no singularity of degree `≥ 4` and no closed causal curve, that is, the line is not a Misner line and is not of degree `≥ 4` (`isCausalLine_iff`). So `ℓ 0`, whose link is at a point of `dS²`, is space-like and « causal » at once, in `N` as in `e(Σ)`; and « causal » says nothing of the closed curves of `N`, which is the point of l.1400–1402.
* **The signs** of the two light-like lines, both: `IsPositiveGlue`, the gluing-map convention, holds; `IsPositive`, the holonomy convention, fails. Which of them is the « positive » of the text is OQ-179; nothing here presumes its answer.
* **The instance** `pair_three_lines`: the triangle of `pair_sphere`, `cosh ℓ = 3`, all the conclusions on one object.
* `isCausalLine_of_lightlike`.

## The proof

`GX.BTZExtension.exists_extension` with `M = e(Σ)`, `F = cut`, at the point `[v₀, 2]`. `F` is closed with connected complement (`isClosed_cut`, `isConnected_compl_rayFrom`), and near this point `F` is the singular set, since the other lines are over `v₁`, `v₂`. The lines of `N` are then read through the embedding, as in `GX.BTZExtension.three_lines`.

## Hypothesis checklist

| l.1399–1402 | here |
|---|---|
| « a pair of light-like […] singular lines » | ✓ two, whole, `IsThreeLines.lightlike` |
| « positive » | ⚠ true for `IsPositiveGlue`, false for `IsPositive`: OQ-179 |
| « and a BTZ-like future singularity » | ✓ one line, of which `N` has the part `r < 1` |
| « all the singular lines are causal, in the sense of Definition » | ✓ `GX.GammaLinkCircle.IsCausalLine`, the three; a condition on the links, true of the space-like `ℓ 0` |
| « a singular spacetime may exhibit […] CCC » | ✓ a closed time-like curve of the regular part |
| « big », « due to a more global phenomenon » | ⚠ not claimed: SCOPE (b) |

## SCOPE (disclosed)

* **(a) Not Matschull's spacetimes.** That `N` or `e(Σ)` is one of the spacetimes of [matschull], or a part of one, is not claimed; the paper was not consulted for this file. Not here: where the particles come from, a boundary at infinity, a horizon.
* **(b) Not his closed curves.** That the curve here is one of the « big CCC » of the text is not claimed. It is owed to the future BTZ-like line alone: `exists_extension` asks for no particle, and applies, by hand, to the static black hole; the particles enter only because they form such a line. Without the added piece there is none in the regular part.
  Whether the row needs a proof, and whether this would be one, is OQ-212, not presumed.
* **(c) What is made for the purpose.** That only a piece is glued, and that the line is cut at `r = 1`. `N` is not maximal, and nothing is said of the points where the piece ends.
* **(d)** « In the causal past », for the light-like lines, is a clause of `IsCollision`, on `e(Σ)`, not restated for `N`. Curves through singular points are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. That `exists_extension` applies, and `isCausalLine_of_lightlike`, are by the first auditor of `T-bbs-photon-pair-hole`; the reading of the lines of `N` follows `GX.BTZExtension.three_lines`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX.PhotonPair

open GX.HSTri GX.BTZExtension SingularChartStructure

/-- **A light-like line of degree `2` is causal**, in the sense of `bbsdef:Hcausal`: its type is not `.misner` and its degree is not `≥ 4`. It is a condition on the link, not on the direction of the line. -/
theorem isCausalLine_of_lightlike {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (h : C.HasType (.lightlike false false 2)) : C.IsCausalLine := by
  rw [GammaLinkCircle.isCausalLine_iff, GammaLinkCircle.hasType_iff.1 h]
  exact ⟨by simp, by simp [LinkType.IsHighDegree]⟩

/-- **Two light-like lines, a future BTZ-like line, all three causal, and a closed time-like curve**: the conclusions of `PhotonTriangle.three_lines`, those of `GX.BTZExtension.three_lines` clause by clause, the light-like lines in place of the time-like ones.
`B` is a lifted structure of the sphere `Σ`, `e(Σ)` its suspension at `κ = −1`, `kept` the open set `e(Σ) ∖ {[v₀, r] : r ≥ 1}`; `𝒩` a singular AdS structure on `N`; `i : kept → N`; `p` the image of the vertex; `ℓ k` the image of the half-line over `v_k`, for `k = 0` its part `r < 1`. The clauses `line_eq` and `vertex_eq` say what `ℓ` and `p` are; the others are assertions on them. -/
structure IsThreeLines (B : LiftedSingularHSStructure Dbl) {N : Type} [TopologicalSpace N] (𝒩 : SingularKStructure (-1) N) (i : kept → N) (p : N) (ℓ : Fin 3 → Set N) : Prop where
  spacetime : IsSingularAdSSpacetime N 𝒩
  connected : ConnectedSpace N
  /-- what of `e(Σ)` embeds: all but `{[v₀, r] : r ≥ 1}` -/
  embedding : ((B.kSuspStructure (-1)).restrictOpens kept).IsIsometricEmbedding 𝒩 i
  line_eq : ∀ k, ℓ k = i '' {z : kept | z.1 ∈ seg k}
  vertex_eq : ∀ z : kept, z.1 ∈ (Susp.O : Set (Susp Dbl)) → i z = p
  /-- nothing else is singular -/
  sing : 𝒩.sing = insert p (⋃ k, ℓ k)
  interaction : 𝒩.IsInteraction p
  disjoint : Pairwise (Function.onFun Disjoint ℓ)
  lines : ∀ k, 𝒩.IsSingularLine (ℓ k)
  all_lines : ∀ ℓ', 𝒩.IsSingularLine ℓ' → ∃ k, ℓ' ⊆ ℓ k
  /-- `ℓ 1`, `ℓ 2`: light-like, of degree `2`, with the two signs, causal -/
  lightlike : ∀ k, k ≠ 0 → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.lightlike false false 2) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧
    C.IsPositiveGlue ∧ ¬ C.IsPositive ∧ C.IsCausalLine ∧ ∀ y ∈ ℓ k, 𝒩.IsSingLinePointVia y Δ
  /-- `ℓ 0`: future BTZ-like, so space-like, and causal in the sense of `IsCausalLine` -/
  btz : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType .btzFuture ∧ C.IsCausalLine ∧ ∀ y ∈ ℓ 0, 𝒩.IsSingLinePointVia y Δ
  /-- no closed causal curve without singular point stays in the image of `e(Σ)` -/
  no_ccc : ∀ γ : ℝ → N, 𝒩.IsClosedCurve (KLe (-1)) γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ 𝒩.sing) → ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ range i
  /-- a closed time-like curve, off the image, in the future of a regular point of it -/
  ctc : ∃ γ : ℝ → N, 𝒩.IsClosedCurve (KLt (-1)) γ ∧ (∀ s, γ s ∉ range i ∧ γ s ∉ 𝒩.sing) ∧ ∃ m : kept, m.1 ∉ (B.kSuspStructure (-1)).sing ∧ γ 0 ∈ 𝒩.chronFuture (i m)

namespace PhotonTriangle

variable (T : PhotonTriangle)

/-- **The part that is taken away does not meet the past of the interaction**: `J⁻(x)`, with the two light-like lines and `I⁻(x)`, is in the part of `e(Σ)` that embeds. -/
theorem causalPast_subset_kept {B : LiftedSingularHSStructure Dbl} {x : Susp Dbl} (h : T.IsCollision B x) (hx : x ∈ (Susp.O : Set (Susp Dbl))) : B.ownCausalPast (-1) x ⊆ (kept : Set (Susp Dbl)) := by
  rw [h.past.2.2]
  rintro z hz ⟨h1, h2⟩
  rcases hz with rfl | hz
  · have h0 : z.r = 0 := hx
    rw [h0] at h1
    exact not_lt.2 h1 one_pos
  · have h3 := (LiftedSingularHSStructure.mem_suspCone_iff.1 hz).2
    rw [h2] at h3
    rcases h3 with h3 | h3
    · exact T.vertex_notMem_hypPart 0 false (T.hypPart_false ▸ h3)
    · exact (T.vertex_mem_photons_iff 0).1 h3 rfl

/-- **Two light-like lines, a future BTZ-like line, all three causal, and a closed time-like curve** (`colI_v1.tex` l.1399–1402, for a light-like pair, in the sense of the module docstring).
For every triangle `T`, let `e(Σ)` be the spacetime of `PhotonTriangle.collision`, for any lifted structure `B` of `Σ`. Take away the part `{[v₀, r] : r ≥ 1}` of its future BTZ-like line. What is left embeds isometrically in a connected singular AdS spacetime `N` with no other singular point, and with a closed time-like curve: `IsThreeLines`. -/
theorem exists_three_lines {B : LiftedSingularHSStructure Dbl} (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) :
    ∃ (N : Type) (_ : TopologicalSpace N) (𝒩 : SingularKStructure (-1) N) (i : kept → N) (p : N) (ℓ : Fin 3 → Set N), IsThreeLines B 𝒩 i p ℓ := by
  have hO : Susp.mk (vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := Susp.mk_mem_O.2 rfl
  have H := T.collision.2 B hB hB' _ hO
  have hs : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  have H2 := H.lightlike (-1)
  have H4 := H.interaction (-1)
  have H5 := H.no_ccc (-1)
  have hM : IsSingularAdSSpacetime (Susp Dbl) (B.kSuspStructure (-1)) := LiftedSingularHSStructure.isSingularKSpacetime (-1) hB' homeoSph2
  obtain ⟨L₀, _, C₀, Δ₀, h1, h2⟩ := H.btz (-1)
  have hsing : ∀ z : Susp Dbl, z ∈ (B.kSuspStructure (-1)).sing ↔ z.r = 0 ∨ ∃ k, z.dir = vertex k := fun z => by
    obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective z
    rcases eq_zero_or_pos r with h | h
    · exact ⟨fun _ => Or.inl h, fun _ => Or.inl (Susp.mk_mem_O.2 h)⟩
    · rw [show Susp.mk (σ, r) ∈ (B.kSuspStructure (-1)).sing ↔ _ from B.mk_mem_kSuspSing_iff (q := (σ, r)) h, Susp.dir_mk_of_pos (q := (σ, r)) h, hs]
      refine ⟨fun ⟨k, hk⟩ => Or.inr ⟨k, hk.symm⟩, fun h' => h'.elim (fun h' => absurd h' h.ne') fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
  -- near `[v₀, 2]` the cut ray is the singular set
  have hnear : ∀ᶠ z in 𝓝 (Susp.mk (vertex 0, (2 : ℝ≥0))), z ∈ cut ↔ z ∈ (B.kSuspStructure (-1)).sing := by
    have hd : (Susp.mk (vertex 0, (2 : ℝ≥0))).dir = vertex 0 := Susp.dir_mk_of_pos (q := (vertex 0, (2 : ℝ≥0))) two_pos
    have e1 : ∀ᶠ z : Susp Dbl in 𝓝 (Susp.mk (vertex 0, (2 : ℝ≥0))), 1 < z.r :=
      (isOpen_lt continuous_const Susp.continuous_r).mem_nhds (show (1 : ℝ≥0) < 2 from one_lt_two)
    have e2 : ∀ k : Fin 3, k ≠ 0 → ∀ᶠ z : Susp Dbl in 𝓝 (Susp.mk (vertex 0, (2 : ℝ≥0))), z.dir ≠ vertex k := fun k hk =>
      (Susp.continuousAt_dir (a := Susp.mk (vertex 0, (2 : ℝ≥0))) (show (0 : ℝ≥0) < 2 from two_pos)).eventually (isOpen_ne.mem_nhds (by rw [hd]; exact vertex_injective.ne hk.symm))
    filter_upwards [e1, e2 1 (by decide), e2 2 (by decide)] with z h3 h4 h5
    rw [hsing]
    refine ⟨fun h => Or.inr ⟨0, h.2⟩, fun h => ⟨h3.le, ?_⟩⟩
    rcases h with h | ⟨k, hk⟩
    · exact absurd h (one_pos.trans h3).ne'
    · fin_cases k
      exacts [hk, absurd hk h4, absurd hk h5]
  obtain ⟨N, _, 𝒩, i, k1, k2, k3, k4, γ, k5, k6, k7⟩ := exists_extension hM isClosed_cut (isConnected_compl_rayFrom _ one_pos) (h2 2 two_pos) h1 hnear
  have hiU : ((B.kSuspStructure (-1)).restrictOpens kept).IsIsoEmbedding 𝒩 i := k3
  have hinj : Function.Injective i := hiU.isOpenEmbedding.injective
  -- the vertex
  have hvU : Susp.mk (vertex 0, 0) ∈ kept := fun h => not_lt.2 h.1 one_pos
  have hpO : ∀ z : kept, z.1 ∈ (Susp.O : Set (Susp Dbl)) → i z = i ⟨_, hvU⟩ := fun z hz => congrArg i (Subtype.ext (Susp.eq_of_mem_O hz hO))
  have hint : 𝒩.IsInteraction (i ⟨_, hvU⟩) := by
    haveI : Nonempty kept := ⟨⟨_, hvU⟩⟩
    refine (CollisionCauchy.isInteraction_iff_of_embedding k3 _).1 ?_
    exact (CollisionCauchy.isInteraction_iff_of_embedding (isIsometricEmbedding_restrictOpens (B.kSuspStructure (-1)) kept) _).2 H4
  have hlink : ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} (k : Fin 3),
      (∀ r : ℝ≥0, 0 < r → (B.kSuspStructure (-1)).IsSingLinePointVia (Susp.mk (vertex k, r)) Δ) →
        ∀ y ∈ i '' {z : kept | z.1 ∈ seg k}, 𝒩.IsSingLinePointVia y Δ := by
    intro L _ C Δ k h y hy
    obtain ⟨⟨_, hzU⟩, ⟨r, hr, rfl⟩, rfl⟩ := hy
    exact IsIsoEmbedding.isSingLinePointVia hiU (IsSingLinePointVia.restrictOpens (h r (seg_pos hr)))
  -- where the singular points are
  have hseg : ∀ (z : kept) (k : Fin 3), 0 < z.1.r → z.1.dir = vertex k → z.1 ∈ seg k := by
    rintro ⟨z, hz⟩ k h0 hd
    obtain ⟨⟨σ, r⟩, rfl⟩ := Susp.mk_surjective z
    have hd' := hd
    rw [Susp.dir_mk_of_pos (q := (σ, r)) h0] at hd'
    obtain rfl : σ = vertex k := hd'
    refine ⟨r, ?_, rfl⟩
    by_cases hk : k = 0
    · subst hk; rw [if_pos rfl]; exact ⟨h0, not_le.1 fun h => hz ⟨h, hd⟩⟩
    · rw [if_neg hk]; exact h0
  have hsegd : ∀ (z : Susp Dbl) (k : Fin 3), z ∈ seg k → 0 < z.r ∧ z.dir = vertex k := by
    rintro _ k ⟨r, hr, rfl⟩
    exact ⟨seg_pos hr, Susp.dir_mk_of_pos (q := (vertex k, r)) (seg_pos hr)⟩
  have hsub : ∀ k, i '' {z : kept | z.1 ∈ seg k} ⊆ 𝒩.sing := by
    rintro k _ ⟨z, hz, rfl⟩
    rw [k4]; exact ⟨z, (hsing z.1).2 (Or.inr ⟨k, (hsegd _ _ hz).2⟩), rfl⟩
  refine ⟨N, inferInstance, 𝒩, i, i ⟨_, hvU⟩, fun k => i '' {z : kept | z.1 ∈ seg k},
    { spacetime := k1
      connected := k2
      embedding := k3
      line_eq := fun _ => rfl
      vertex_eq := hpO
      sing := ?_
      interaction := hint
      disjoint := ?_
      lines := ?_
      all_lines := ?_
      lightlike := ?_
      btz := ⟨L₀, _, C₀, Δ₀, h1, GammaLinkCircle.btz_isCausalLine (Or.inr h1), hlink 0 h2⟩
      no_ccc := ?_
      ctc := ⟨γ, k5, k6, k7⟩ }⟩
  · ext y
    constructor
    · intro hy
      rw [k4] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rcases eq_zero_or_pos z.1.r with h | h
      · exact Or.inl (hpO z h)
      · obtain ⟨k, hk⟩ := ((hsing z.1).1 hz).resolve_left h.ne'
        exact Or.inr (mem_iUnion.2 ⟨k, z, hseg z k h hk, rfl⟩)
    · rintro (rfl | hy)
      · exact hint.1
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hy; exact hsub k hk
  · intro k l hkl
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    obtain rfl := hinj h
    exact hkl (vertex_injective ((hsegd _ _ hz).2.symm.trans (hsegd _ _ hw).2))
  · intro k
    refine ⟨?_, hsub k, fun y hy => ⟨hsub k hy, ?_⟩⟩
    · refine IsConnected.image ?_ _ hiU.isOpenEmbedding.continuous.continuousOn
      exact (isConnected_seg k).preimage_of_isOpenMap Subtype.val_injective kept.2.isOpenMap_subtype_val (by rw [Subtype.range_val]; exact seg_subset k)
    · by_cases hk : k = 0
      · subst hk; exact ⟨L₀, _, C₀, Δ₀, hlink 0 h2 y hy⟩
      · obtain ⟨L, _, C, Δ, -, -, -, -, -, h⟩ := H2 k hk
        exact ⟨L, _, C, Δ, hlink k h y hy⟩
  · intro ℓ' hℓ
    have hr : ℓ' ⊆ range i := fun y hy => by
      have := hℓ.2.1 hy
      rw [k4] at this
      exact image_subset_range _ _ this
    have hc := (hℓ.1.preimage_of_isOpenMap hinj hiU.isOpenEmbedding.isOpenMap hr).image (Subtype.val : kept → Susp Dbl) continuous_subtype_val.continuousOn
    obtain ⟨z₀, hz₀⟩ := hc.1
    have hO' : ∀ z ∈ (Subtype.val : kept → Susp Dbl) '' (i ⁻¹' ℓ'), z ∉ (Susp.O : Set (Susp Dbl)) := by
      rintro _ ⟨z, hz, rfl⟩ h
      exact hint.2 ℓ' hℓ (hpO z h ▸ hz)
    obtain ⟨j1, j2⟩ := BigBangFuture.subset_ray_of_isPreconnected hB' (κ := -1) hc.2 (by
      rintro _ ⟨z, hz, rfl⟩
      have := hℓ.2.1 hz
      rw [k4] at this
      obtain ⟨w, hw, e⟩ := this
      exact hinj e ▸ hw) hO' hz₀
    rw [hs] at j1
    obtain ⟨k, hk⟩ := j1
    refine ⟨k, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := hr hy
    obtain ⟨j3, j4⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 (j2 ⟨z, hy, rfl⟩)
    exact ⟨z, hseg z k j3 (Eq.trans j4 hk.symm), rfl⟩
  · intro k hk
    obtain ⟨L, _, C, Δ, h3, h4, h5, h6, h7, h⟩ := H2 k hk
    exact ⟨L, _, C, Δ, h3, h4, h5, h6, h7, isCausalLine_of_lightlike h3, hlink k h⟩
  · intro c hc hreg
    by_contra hcon
    push Not at hcon
    obtain ⟨φ, f1, f2, f3⟩ := k3
    have ht : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ φ.symm.source := fun s hs => by
      obtain ⟨z, hz⟩ := hcon s hs
      rw [← hz, ← f2]; exact φ.map_source (f1 ▸ mem_univ z)
    obtain ⟨χ, g1, g2, g3⟩ := isIsometricEmbedding_restrictOpens (B.kSuspStructure (-1)) kept (h := ⟨⟨_, hvU⟩⟩)
    have h6 := f3.symm.isClosedCurve (isKInvariant_kle (-1)) hc ht
    refine H5 ⟨_, g3.isClosedCurve (isKInvariant_kle (-1)) h6 fun s _ => g1 ▸ mem_univ _, fun s hs h => ?_⟩
    have h7 := (g3.1 _ (g1 ▸ mem_univ _)).1 h
    exact hreg s hs ((f3.symm.1 _ (ht s hs)).1 h7)

/-- **The three lines and the closed curve**, with `e(Σ)` itself beside them: there is a lifted structure of `Σ`, and for every one, `e(Σ)` is the collision of the two light-like particles (`IsCollision`), without closed causal curve in its regular part; `J⁻(x)` is in the part that embeds; and there is an `N` as in `IsThreeLines`. -/
theorem three_lines : (∃ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double ∧ IsLiftedSingularHSSurface Dbl B) ∧
    ∀ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double → IsLiftedSingularHSSurface Dbl B →
      (∀ x ∈ (Susp.O : Set (Susp Dbl)), T.IsCollision B x ∧ B.ownCausalPast (-1) x ⊆ (kept : Set (Susp Dbl))) ∧ ¬ (B.kSuspStructure (-1)).HasRegCCC ∧
      ∃ (N : Type) (_ : TopologicalSpace N) (𝒩 : SingularKStructure (-1) N) (i : kept → N) (p : N) (ℓ : Fin 3 → Set N), IsThreeLines B 𝒩 i p ℓ :=
  ⟨T.collision.1, fun B hB hB' => ⟨fun x hx => ⟨T.collision.2 B hB hB' x hx, T.causalPast_subset_kept (T.collision.2 B hB hB' x hx) hx⟩,
    (T.collision.2 B hB hB' (Susp.mk (vertex 0, 0)) (Susp.mk_mem_O.2 rfl)).no_ccc (-1), T.exists_three_lines hB hB'⟩⟩

end PhotonTriangle

/-- **The instance**: the triangle `pair` of `pair_sphere`, `v₀ = (0, 1, 0)`, `v₁ = (−√2, 1, −1)`, `v₂ = (−√2, 1, 1)`, `cosh ℓ = 3`. One lifted structure `B` of its double, one vertex `x`, one `N`, and all the conclusions on them. -/
theorem pair_three_lines : (pair.v 0 = mink3 0 1 0 ∧ pair.v 1 = mink3 (-√2) 1 (-1) ∧ pair.v 2 = mink3 (-√2) 1 1) ∧ cosh pair.rap = 3 ∧
    ∃ B : LiftedSingularHSStructure Dbl, B.toSingular = pair.double ∧ IsLiftedSingularHSSurface Dbl B ∧
      ∃ x ∈ (Susp.O : Set (Susp Dbl)), pair.IsCollision B x ∧ B.ownCausalPast (-1) x ⊆ (kept : Set (Susp Dbl)) ∧ ¬ (B.kSuspStructure (-1)).HasRegCCC ∧
        ∃ (N : Type) (_ : TopologicalSpace N) (𝒩 : SingularKStructure (-1) N) (i : kept → N) (p : N) (ℓ : Fin 3 → Set N), IsThreeLines B 𝒩 i p ℓ := by
  obtain ⟨a, b, -⟩ := pair_hole
  obtain ⟨⟨B, h1, h2⟩, h⟩ := pair.three_lines
  obtain ⟨h3, h4, h5⟩ := h B h1 h2
  exact ⟨a, b, B, h1, h2, Susp.mk (vertex 0, 0), Susp.mk_mem_O.2 rfl, (h3 _ (Susp.mk_mem_O.2 rfl)).1, (h3 _ (Susp.mk_mem_O.2 rfl)).2, h4, h5⟩

end GX.PhotonPair
