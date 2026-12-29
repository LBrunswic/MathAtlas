import GX.BBS.InteractionExtension

/-!
# BBS § 6.5: a spacetime with interactions has a greatest globally hyperbolic extension with no new interaction; the maximal one is unique

Target `T-bbs-s6-max-unique` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; `papers/bbs/NOTES-3+1.md` N75 § 2), the second paragraph of `bbsrem:uniqueness_maximal_globally_hyperbolic` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2773–2779). No label is marked. `l.` is a line of that file. 0 `sorry`, standard axioms only.

> However, the uniqueness of the maximal globally hyperbolic extension holds in the case of interactions, if one stipulates than no new interactions can be introduced. The point is to consider the maximal extension in the future of a Cauchy surface in the future of all interactions, and the maximal extension in the past of a Cauchy surface contained in the past of all interactions. (l.2773–2779)

## Main declarations

* **The class** `HasParticleLines A`: a singular point that is not an interaction is on a particle. `HasParticleLines.hasIsolatedInteractions`: with it the interactions of a singular AdS spacetime are isolated. `IsExtensionNoNew A S 𝒴 g`: `g : (M, S) → Y` is a Cauchy embedding in a singular AdS spacetime, second countable, its lines particles, with its interactions in `g(M)`. `IsMaximalNoNew`: every such extension is onto.
* **What passes to an extension** `hasClause_extension`: the clause of record at the interactions. `causallyConvexIn_range` and `IsExtensionNoNew.change`: `bbslem:causalconvex` and `bbsrem:cauchy_embedding_image_cauchy` with interactions, so the choice of `S` in `M` does not matter.
* **After all the interactions** `exists_part`: a Cauchy surface with no interaction on it or after it has a neighbourhood with particles only that no causal curve towards the future leaves; the same before all the interactions. This was a hypothesis in `GX.InteractionExtension`.
* **The greatest extension** `exists_greatest`: `S₁` and `S₂` are Cauchy surfaces of `M`, no interaction on `S₁` or before it, none on `S₂` or after it. There is `X`, an extension with no new interaction, in which every other one embeds over `M`, in one way, as a Cauchy embedding.
* **The paragraph** `exists_unique_maximal`: `X` is maximal, and every other maximal extension with no new interaction is isometric to it by one isometry that is the identity on `M`.
* **When interactions may be introduced** (l.2766–2771) `exists_two_maximal`: if `M` has an interaction, its part `U` after the interactions has two extensions, `N` without interaction and `X` with those of `M`, each maximal among those with no other interaction than its own, not isometric. It is not the claim of l.2767–2768: SCOPE (d).
* **Instance** `instance_maximal`: for every triangle `T`, a neighbourhood of the vertex of `e(Σ)`, `Σ` the double of `T`, has all the hypotheses at once, with one interaction, `S₁` before it and `S₂` after it.
* **Tools** `exists_box`: a curve that starts just before a sided surface meets it or stays in a compact set. `mem_of_mem_closure`. `le_of_tendsto_start`: `GX.CollisionCauchy.le_of_tendsto_interaction` at the past end. `exists_cauchy_level`: a level of a time function as a Cauchy surface. `isCauchySurfaceV_of_part`.

## The proof

*The part `Y⁺` of an extension `Y`*: `U`, the neighbourhood of `exists_part` in `M`, with what is not before `S₂` in `Y`. It is open, a future set because `M` is causally convex in `Y`, without interaction, and `S₂` is a Cauchy surface of it. So it has a maximal extension, which is that of `(U, S₂)`, `N`; what is reached from `S₂` goes in `N⁺`, hence in `X` (`exists_sidePiece`). The same before `S₁`. A point of `Y` neither in `Y⁺` nor in `Y⁻` is after `S₁` and before `S₂`, so in `M`. The three maps agree and together are injective, by convexity of `M` in `Y` and in `X` (`exists_embedding`).
*The neighbourhood `U`*: near a point of `S₂` a curve that starts before `S₂` and does not meet it stays in a compact set of a static chart, `S₂` being there the graph of a strict function; so it does not end at an interaction.
*The instance*: `t`, `σ` the static time and the distance to the axis; the domain is `{|t| + σ < 1}` off the past cone of the vertex, `{t > −1/2}` in it; the surfaces are near `{min(3t + 1, 2t + 1 − σ) = 0}` and `{2t + σ = 1}`.

## Hypothesis checklist

| the text | here |
|---|---|
| `M` a globally hyperbolic singular AdS spacetime, with interactions | ✓ `IsSingularAdSSpacetime`, the Cauchy surfaces `S₁`, `S₂`; `SecondCountableTopology`, not empty |
| « only massive particules » (l.2277), beside the interactions | ⚠ `HasParticleLines`, any cone angle |
| `S₂` « in the future of all interactions », `S₁` « in the past of all interactions » | ✓ no interaction on `S₂` or after it, none on `S₁` or before it; nothing else is asked, not that `S₁` is before `S₂` |
| compact Cauchy surfaces (l.2578) | ✓ weakened: not asked |
| extension (l.2582, l.2654) | ✓ Cauchy embedding, for any Cauchy surface of `M` |
| causal curves at an interaction | ⚠ `HasClause M`: SCOPE (a) |

## SCOPE (disclosed)

* **(a) `HasClause`** is asked of `M`, not of the extensions: every causal curve that is only continuous at an interaction has there the clause of record (DEC-269 (c)). The text does not say it. It is proved in the instance. It follows from the existence of a Cauchy surface: `GX.InteractionClauseCauchy.hasClause_of_cauchy`; the theorems of this file without it are there, `exists_unique_maximal_of_cauchy`.
* **(b) That `S₁` and `S₂` exist** is presupposed by l.2775–2777, and asked here; where there are none, nothing is said.
* **(c) A competitor** is second countable (DEC-274 (a)), in the universe of `M`, and contains `M` with a Cauchy surface of `M` as a Cauchy surface; `M` in a larger spacetime where no Cauchy surface of `M` is one is not an extension (l.2582). Its lines are particles: nothing is said of extensions with a tachyon or a photon.
* **(d)** Nothing is said here of a maximal extension among all the spacetimes with interactions: it is `GX.InteractionExists.exists_maximal_extension`. `exists_two_maximal` compares two spacetimes that are each maximal for its own interactions. It does not say that no spacetime contains both over `U`: by hand, if `M` has one interaction and two particles leave it, `N` is a part of `X`. Two extensions with no common one are in `GX.CollisionCauchy.exists_two_extensions`.
* **(e)** The surfaces of the instance are not compact.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports. `mem_of_mem_closure` follows `GX.mem_of_mem_closure_of_isCauchySurface`; the two lemmas of section 6 and `hypRegion_false_nonempty`, `exists_curve_to_vertex` follow those of `GX.CollisionCauchy` for the other direction of time.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SingularChartStructure GX.CollisionCauchy GX.InteractionExtension

namespace GX.InteractionMaximal

/-! ## 1. The singular points off the interactions, and the clause at the interactions, for an extension -/

section Class

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] {A : SingularKStructure (-1) M} {𝒴 : SingularKStructure (-1) Y} {g : M → Y}

/-- **Every singular line is a particle** (l.2276): a singular point that is not an interaction is on a time-like line. The interactions are any. -/
def HasParticleLines (A : SingularKStructure (-1) M) : Prop :=
  ∀ x ∈ A.sing, ¬ A.IsInteraction x → ∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData),
    A.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((Γ.pt : HS 2) : Causal.Minkowski 2) < 0

/-- An open part without interaction is a spacetime of particles. -/
theorem HasParticleLines.restrictOpens (h : HasParticleLines A) {O : Opens M} (hO : ∀ x ∈ O, ¬ A.IsInteraction x) : (A.restrictOpens O).IsParticleStructure :=
  fun y hy => let ⟨L, tL, Γ, Δ, h1, h2⟩ := h y hy (hO y y.2); ⟨L, tL, Γ, Δ, h1.restrictOpens, h2⟩

theorem HasParticleLines.of_particles (h : A.IsParticleStructure) : HasParticleLines A := fun x hx _ => h x hx

/-- The open set of the points that are not interactions. -/
def off (A : SingularKStructure (-1) M) : Opens M := ⟨{x | A.IsInteraction x}ᶜ, A.isClosed_setOf_isInteraction.isOpen_compl⟩

theorem HasParticleLines.off (h : HasParticleLines A) : (A.restrictOpens (off A)).IsParticleStructure := h.restrictOpens fun _ hx => hx

/-- **The interactions of a singular AdS spacetime are isolated** (l.992), here with particles around them. -/
theorem HasParticleLines.hasIsolatedInteractions (h : HasParticleLines A) (hM : IsSingularAdSSpacetime M A) : HasIsolatedInteractions A := by
  intro x
  rw [eventually_nhdsWithin_iff]
  have key : ∀ᶠ y in 𝓝 x, y ≠ x → ¬ A.IsInteraction y := by
    by_cases hx : A.IsInteraction x
    · obtain ⟨U, hU, hs⟩ := IsSingularKSpacetime.exists_nhds_subsingleton hM x
      filter_upwards [hU] with y hy hne hi using hne (hs ⟨hi, hy⟩ ⟨hx, mem_of_mem_nhds hU⟩)
    · filter_upwards [(InteractionMaximal.off A).isOpen.mem_nhds hx] with y hy _ using hy
  filter_upwards [key] with y hy hne using ⟨InteractionMaximal.off A, hy hne, h.off⟩

/-- An isometric embedding reads a particle at a point as one at its image. -/
theorem exists_line_image (hg : A.IsIsometricEmbedding 𝒴 g) (h : HasParticleLines A) {x : M} (hx : g x ∈ 𝒴.sing) (hn : ¬ 𝒴.IsInteraction (g x)) :
    ∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData), 𝒴.IsSingLinePointVia (g x) Δ ∧ Causal.Flat.minkQ ((Γ.pt : HS 2) : Causal.Minkowski 2) < 0 := by
  have hn' : ¬ A.IsInteraction x := fun h1 => hn ((isInteraction_iff_of_embedding hg x).1 h1)
  obtain ⟨ψ, hs, rfl, hψ⟩ := hg
  have hxs : x ∈ ψ.source := hs ▸ mem_univ x
  obtain ⟨L, tL, Γ, Δ, ⟨φ, h1, h2, h3⟩, h4⟩ := h x ((hψ.1 x hxs).1 hx) hn'
  refine ⟨L, tL, Γ, Δ, ⟨ψ.symm.trans φ, ?_, ?_, hψ.symm.trans h3⟩, h4⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ψ.map_source hxs, by show ψ.symm (ψ x) ∈ φ.source; rwa [ψ.left_inv hxs]⟩
  · show φ (ψ.symm (ψ x)) ∈ _; rwa [ψ.left_inv hxs]

theorem isCurve_comp (hg : A.IsIsometricEmbedding 𝒴 g) {γ : ℝ → M} (hγ : A.IsCurve (KLe (-1)) γ) : 𝒴.IsCurve (KLe (-1)) (g ∘ γ) := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := hg
  exact hψ.isCurve (isKInvariant_kle _) hγ fun _ _ => hs ▸ mem_univ _

/-- A causal curve in the image of an isometric embedding is lifted. -/
theorem exists_lift (hg : A.IsIsometricEmbedding 𝒴 g) {γ : ℝ → Y} (hγ : 𝒴.IsCurve (KLe (-1)) γ) (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range g) :
    ∃ δ : ℝ → M, A.IsCurve (KLe (-1)) δ ∧ ∀ s ∈ Icc (0 : ℝ) 1, g (δ s) = γ s := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := hg
  have ht : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ.target := fun s hs' => by obtain ⟨x, hx⟩ := h s hs'; rw [← hx]; exact ψ.map_source (hs ▸ mem_univ x)
  exact ⟨ψ.symm ∘ γ, hψ.symm.isCurve (isKInvariant_kle _) hγ ht, fun s hs' => ψ.right_inv (ht s hs')⟩

/-- **The clause at the interactions passes to an extension with no new interaction**: it is asked near the interactions only, and near them the extension
is `M`. -/
theorem hasClause_extension (hV : HasClause A) (hg : A.IsIsometricEmbedding 𝒴 g) (hi : ∀ y, 𝒴.IsInteraction y → y ∈ range g) : HasClause 𝒴 := by
  intro γ hγ
  refine ⟨hγ, fun s hs hint => ?_⟩
  have h1 : ∀ᶠ u in 𝓝[Icc 0 1] s, γ u ∈ range g := (hγ.1 s hs).eventually (hg.isOpenEmbedding.isOpen_range.mem_nhds (hi _ hint))
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set a := max 0 (s - δ / 2) with ha
  set b := min 1 (s + δ / 2) with hb
  have has : a ≤ s := max_le hs.1 (by linarith)
  have hsb : s ≤ b := le_min hs.2 (by linarith)
  have hab : a < b := lt_min (max_lt one_pos (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith))
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have ha' : s - δ / 2 ≤ a := le_max_right _ _
  have hb' : b ≤ s + δ / 2 := min_le_right _ _
  have h3 := hγ.comp_affine ha0 hab hb1
  obtain ⟨δ', h4, h5⟩ := exists_lift hg h3 fun r hr => by
    have k1 : a ≤ a + (b - a) * r := by nlinarith [hr.1]
    have k2 : a + (b - a) * r ≤ b := by nlinarith [hr.2]
    refine h2 ⟨?_, ha0.trans k1, k2.trans hb1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have h6 : 𝒴.IsCurveV (KLe (-1)) fun r => γ (a + (b - a) * r) := isCurveV_congr (dir_comp true hg (hV _ h4)) fun r hr => (h5 r hr).symm
  have hw := affine_window (γ := γ) one_pos hab (a := 0) (b := 1) (a' := a) (b' := b) (s := s)
    (by rcases le_total (s - δ / 2) 0 with h | h
        · exact Or.inr (by rw [ha, max_eq_left h])
        · exact Or.inl (by rw [ha, max_eq_right h]; linarith))
    (by rcases le_total 1 (s + δ / 2) with h | h
        · exact Or.inr (by rw [hb, min_eq_left h])
        · exact Or.inl (by rw [hb, min_eq_right h]; linarith))
  simp only [sub_zero, one_mul, zero_add] at hw
  have e : γ s = (fun r => γ (a + (b - a) * r)) ((s - a) / (b - a)) := by
    show _ = γ (a + (b - a) * _); rw [mul_div_cancel₀ _ (by linarith : b - a ≠ 0)]; congr 1; ring
  refine vertexClause_transfer (γ := fun r => γ (a + (b - a) * r)) (t := (s - a) / (b - a)) e (f := fun u => (u - a) / (b - a)) hw
    (fun u v huv => div_lt_div_of_pos_right (by linarith) (by linarith)) (h6.2 _ ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩ ?_)
  rw [← e]; exact hint

end Class

/-! ## 2. The order of a spacetime with interactions and a Cauchy surface -/

section Order

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] {A : SingularKStructure (-1) M} {S : Set M} {𝒴 : SingularKStructure (-1) Y} {g : M → Y}

/-- Along a causal curve, read in the direction `b`. -/
theorem le_of_dir (b : Bool) {γ : ℝ → M} (hγ : dir b (A.IsCurveV (KLe (-1))) γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    (dirC b (leCausality A)).le ⊤ (γ s) (γ t) := by
  have key : ∀ {γ : ℝ → M}, A.IsCurve (KLe (-1)) γ → ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t → (leCausality A).le ⊤ (γ s) (γ t) := fun hγ _ _ hs ht hst =>
    ((causalCurveIn_iff (A := A) (by norm_num)).2 (InextensibleCurves.isCausalCurveOver_Icc_iff.2 hγ)).le_of_le hs ht hst
  cases b
  · have := key (IsCurveV.isCurve hγ) (s := 1 - t) (t := 1 - s) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
    simp only [sub_sub_cancel] at this
    exact this
  · exact key (IsCurveV.isCurve hγ) hs ht hst

theorem exists_dir (hV : HasClause A) (b : Bool) {x y : M} (h : (dirC b (leCausality A)).le ⊤ x y) : ∃ γ, dir b (A.IsCurveV (KLe (-1))) γ ∧ γ 0 = x ∧ γ 1 = y := by
  cases b
  · obtain ⟨γ, hγ, -, h0, h1⟩ := (le_iff (by norm_num)).1 h
    refine ⟨fun t => γ (1 - t), ?_, by simpa using h1, by simpa using h0⟩
    show A.IsCurveV _ _
    simpa using hV γ hγ
  · obtain ⟨γ, hγ, -, h0, h1⟩ := (le_iff (by norm_num)).1 h
    exact ⟨γ, hV γ hγ, h0, h1⟩

theorem mem_reached_iff (hV : HasClause A) (b : Bool) {y : M} : y ∈ reached b A S ↔ ∃ s ∈ S, (dirC b (leCausality A)).le ⊤ s y :=
  ⟨fun ⟨γ, hγ, h0, h1⟩ => ⟨γ 0, h0, h1 ▸ le_of_dir b hγ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one⟩,
    fun ⟨_, hs, h⟩ => let ⟨γ, hγ, h0, h1⟩ := exists_dir hV b h; ⟨γ, hγ, h0 ▸ hs, h1⟩⟩

theorem subset_reached (b : Bool) (hV : HasClause A) : S ⊆ reached b A S := fun s hs => (mem_reached_iff hV b).2 ⟨s, hs, (dirC b _).le_refl trivial⟩

theorem dirC_not_le (b : Bool) {x y : M} : (dirC (!b) (leCausality A)).le ⊤ x y ↔ (dirC b (leCausality A)).le ⊤ y x := by
  cases b <;> exact Iff.rfl

theorem mem_of_between_dir (hV : HasClause A) (hS : IsCauchySurfaceV A S) (b : Bool) {s y s' : M} (hs : s ∈ S) (hs' : s' ∈ S)
    (h1 : (dirC b (leCausality A)).le ⊤ s y) (h2 : (dirC b (leCausality A)).le ⊤ y s') : y ∈ S := by
  cases b
  · exact mem_of_between hV hS hs' hs h2 h1
  · exact mem_of_between hV hS hs hs' h1 h2

/-- A curve of record between two points of a Cauchy surface is constant. -/
theorem eq_of_le (hV : HasClause A) (hS : IsCauchySurfaceV A S) {s s' : M} (hs : s ∈ S) (hs' : s' ∈ S) (h : (leCausality A).le ⊤ s s') : s = s' := by
  obtain ⟨γ, hγ, -, h0, h1⟩ := (le_iff (by norm_num)).1 h
  by_contra hne
  exact hS.2.1 γ (hV γ hγ) (fun _ _ => trivial) (h0 ▸ hs) (h1 ▸ hs') ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => hne (by rw [← h0, ← h1, e])⟩

/-- **A spacetime with a Cauchy surface is causal**, with its interactions. -/
theorem isCausal [T2Space M] (hV : HasClause A) (hS : IsCauchySurfaceV A S) : (leCausality A).IsCausal :=
  GX.CylindricalRetract.isCausal_of_isCauchySurface CollisionCauchy.causallyArcConnected (isCauchySurface_leCausality hV hS) fun _ hs _ h1 h2 =>
    (eq_of_le hV hS hs (mem_of_between hV hS hs hs h1 h2) h1).symm

variable [T2Space M] [SecondCountableTopology M]

theorem reached_or (hV : HasClause A) (hS : IsCauchySurfaceV A S) (b : Bool) (y : M) : y ∈ reached b A S ∨ y ∈ reached (!b) A S := by
  rw [mem_reached_iff hV, mem_reached_iff hV]
  have := before_or_after hV hS y
  cases b
  · exact this
  · exact this.symm

/-- Near a point off `S` that is after (before) `S`, all is. -/
theorem reached_mem_nhds (hV : HasClause A) (hS : IsCauchySurfaceV A S) (hM : IsTopologicalManifold 3 M) (hI : HasIsolatedInteractions A) (b : Bool) {x : M}
    (hx : x ∈ reached b A S) (hxS : x ∉ S) : reached b A S ∈ 𝓝 x := by
  have hc := isClosed_reached hV hS hM hI (!b)
  have h1 : x ∉ reached (!b) A S := fun h => by
    obtain ⟨s, hs, h2⟩ := (mem_reached_iff hV b).1 hx
    obtain ⟨s', hs', h3⟩ := (mem_reached_iff hV _).1 h
    exact hxS (mem_of_between_dir hV hS b hs hs' h2 ((dirC_not_le b).1 h3))
  filter_upwards [hc.isOpen_compl.mem_nhds h1] with y hy using (reached_or hV hS b y).resolve_right hy

/-- A space-like surface met once by every inextensible curve of `leCausality A` is a Cauchy surface. -/
theorem isCauchySurfaceV_of (hV : HasClause A) (hcaus : (leCausality A).IsCausal) (h1 : A.IsSpacelikeSurface S) (h2 : (leCausality A).IsCauchySurface S) : IsCauchySurfaceV A S := by
  refine ⟨h1, ?_, fun I c hc => ?_⟩
  · rintro γ hγ - h0 h1 ⟨s, hs, hne⟩
    have hac := h2.isAcausal_of_t1_secondCountable CollisionCauchy.causallyArcConnected
    have k1 := le_of_dir true (γ := γ) hγ ⟨le_rfl, zero_le_one⟩ hs hs.1
    have k2 := le_of_dir true (γ := γ) hγ hs ⟨zero_le_one, le_rfl⟩ hs.2
    have e := hac _ h0 _ h1 ((leCausality A).le_trans k1 k2)
    exact hne (hcaus (e ▸ k2) k1)
  · have e : A.IsCurveV (KLe (-1)) = A.IsCurve (KLe (-1)) := funext fun γ => propext ⟨fun h => h.isCurve, hV γ⟩
    rw [e, isInextendibleFor_iff] at hc
    exact (h2 I c ((inextensible_iff (by norm_num)).2 hc)).exists

omit [T2Space M] [SecondCountableTopology M] in
/-- An isometric embedding is a morphism for the causal relations of the two structures. -/
theorem isEMorphism (hg : A.IsIsometricEmbedding 𝒴 g) : Causal.IsEMorphism (leCausality A) (leCausality 𝒴) g where
  continuousOn := hg.isOpenEmbedding.continuous.continuousOn
  isOpen_image V _ := hg.isOpenEmbedding.isOpenMap _ V.isOpen
  map_le V U _ hVU x y h := by
    obtain ⟨γ, hγ, h1, h2, h3⟩ := (le_iff (by norm_num)).1 h
    exact (le_iff (by norm_num)).2 ⟨_, isCurve_comp hg hγ, fun s hs => hVU (h1 s hs), congrArg g h2, congrArg g h3⟩
  map_lt V U _ hVU x y h := h.elim
  locally x _ := by
    refine ⟨⊤, le_rfl, trivial, hg.injective.injOn, fun V' _ U hU y hy z hz => ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => h.elim, fun h => h.elim⟩⟩⟩
    · obtain ⟨γ, hγ, h1, h2, h3⟩ := (le_iff (by norm_num)).1 h
      exact (le_iff (by norm_num)).2 ⟨_, isCurve_comp hg hγ, fun s hs => hU.ge ⟨_, h1 s hs, rfl⟩, congrArg g h2, congrArg g h3⟩
    · obtain ⟨γ, hγ, h1, h2, h3⟩ := (le_iff (by norm_num)).1 h
      have h1' : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ g '' V' := fun s hs => hU.le (h1 s hs)
      obtain ⟨δ, hδ, h4⟩ := exists_lift hg hγ fun s hs => image_subset_range _ _ (h1' s hs)
      refine (le_iff (by norm_num)).2 ⟨δ, hδ, fun s hs => ?_, hg.injective ((h4 0 ⟨le_rfl, zero_le_one⟩).trans h2), hg.injective ((h4 1 ⟨zero_le_one, le_rfl⟩).trans h3)⟩
      obtain ⟨v, hv, h5⟩ := h1' s hs
      exact hg.injective (h5.trans (h4 s hs).symm) ▸ hv

variable [T2Space Y] [SecondCountableTopology Y]

omit [T2Space M] [SecondCountableTopology M] in
/-- **`Y` contains `M` as a causally convex part** (`bbslem:causalconvex`, with interactions): the image of a Cauchy embedding is causally convex. -/
theorem causallyConvexIn_range (hVA : HasClause A) (hVY : HasClause 𝒴) (hg : A.IsIsometricEmbedding 𝒴 g) (hS : IsCauchySurfaceV A S)
    (hSY : IsCauchySurfaceV 𝒴 (g '' S)) : (leCausality 𝒴).CausallyConvexIn (range g) ⊤ := by
  have hW : (hg.rangeOpens : Set Y) = g '' ((⊤ : Opens M) : Set M) := by simp [IsIsometricEmbedding.rangeOpens]
  have hSW : (leCausality 𝒴).IsCauchySurfaceOn hg.rangeOpens (g '' S) :=
    (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism hg) hg.injective.injOn le_rfl hW (fun _ _ => trivial)).1 (isCauchySurface_leCausality hVA hS)
  exact Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn (A := hg.rangeOpens) (isCausal hVY hSY) CollisionCauchy.causallyArcConnected
    (Causal.Causality.curvesExtendOn_of_t1_secondCountable _ ⊤) le_top (image_subset_range g S) hSW (isCauchySurface_leCausality hVY hSY)

omit [T2Space M] [SecondCountableTopology M] in
theorem mem_range_of_between (hVA : HasClause A) (hVY : HasClause 𝒴) (hg : A.IsIsometricEmbedding 𝒴 g) (hS : IsCauchySurfaceV A S)
    (hSY : IsCauchySurfaceV 𝒴 (g '' S)) (b : Bool) {x y z : Y} (h1 : (dirC b (leCausality 𝒴)).le ⊤ x y) (h2 : (dirC b (leCausality 𝒴)).le ⊤ y z) (hx : x ∈ range g)
    (hz : z ∈ range g) : y ∈ range g := by
  have h := causallyConvexIn_range hVA hVY hg hS hSY
  cases b
  · exact h.2 _ hz _ hx ⟨⟨x, rfl, h1⟩, ⟨z, rfl, h2⟩⟩
  · exact h.2 _ hx _ hz ⟨⟨z, rfl, h2⟩, ⟨x, rfl, h1⟩⟩

omit [T2Space M] [SecondCountableTopology M] in
/-- The relation of `Y` between two points of `M` is that of `M`. -/
theorem le_iff_image (hVA : HasClause A) (hVY : HasClause 𝒴) (hg : A.IsIsometricEmbedding 𝒴 g) (hS : IsCauchySurfaceV A S)
    (hSY : IsCauchySurfaceV 𝒴 (g '' S)) (b : Bool) {x y : M} : (dirC b (leCausality 𝒴)).le ⊤ (g x) (g y) ↔ (dirC b (leCausality A)).le ⊤ x y := by
  have key : ∀ x y : M, (leCausality 𝒴).le ⊤ (g x) (g y) ↔ (leCausality A).le ⊤ x y := fun x y => by
    refine ⟨fun h => ?_, fun h => (isEMorphism hg).map_le ⊤ ⊤ le_rfl (fun _ _ => trivial) h⟩
    obtain ⟨γ, hγ, h0, h1⟩ := exists_dir hVY true h
    obtain ⟨δ, hδ, h4⟩ := exists_lift hg (IsCurveV.isCurve hγ) fun s hs => mem_range_of_between hVA hVY hg hS hSY true (h0 ▸ le_of_dir true hγ ⟨le_rfl, zero_le_one⟩ hs hs.1)
      (h1 ▸ le_of_dir true hγ hs ⟨zero_le_one, le_rfl⟩ hs.2) (mem_range_self x) (mem_range_self y)
    exact (le_iff (by norm_num)).2 ⟨δ, hδ, fun _ _ => trivial, hg.injective ((h4 0 ⟨le_rfl, zero_le_one⟩).trans h0), hg.injective ((h4 1 ⟨zero_le_one, le_rfl⟩).trans h1)⟩
  cases b
  · exact key y x
  · exact key x y

end Order

/-! ## 3. A Cauchy surface after all the interactions has a neighbourhood without interaction that no curve leaves -/

section Box

open Metric

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S P F : Set M}

/-- **A curve that starts just before `S` meets `S` or stays in a compact set.** `S` has two sides in a locally static `C`, `x ∈ S`: there is a neighbourhood `V` of
`x` and a compact `K` such that a causal curve that starts in `V`, before `S`, and does not meet `S` stays in `K`: `S` is a strict graph, and the curve is under it. -/
theorem exists_box [T2Space M] (hl : GX.CauchyTrap.IsLocStatic C) (hs : GX.SlicePushOff.IsSided C S P F) {x : M} (hx : x ∈ S) :
    ∃ V ∈ 𝓝 x, ∃ K, IsCompact K ∧ ∀ (c : ℝ → M) (T : ℝ), 0 ≤ T → C.CausalCurveOn ⊤ c 0 T → c 0 ∈ V → c 0 ∈ P → (∀ t ∈ Icc 0 T, c t ∉ S) → ∀ t ∈ Icc 0 T, c t ∈ K := by
  obtain ⟨X, _, _, _, e, hxe, he⟩ := hl x
  obtain ⟨f, ρ, hg⟩ := GX.CauchyTrap.exists_isGraphAt_of_isSided hs he hxe hx
  have hstr := GX.CylindricalCaps.isStrictOn_of_isGraphAt hg
  have hfa := GX.CylindricalCaps.fst_eq hg hxe hx
  obtain ⟨hρ, hρt, hgr, -⟩ := hg
  set a := (e x).2 with ha
  obtain ⟨R₀, hR₀, hK₀⟩ := Metric.exists_isCompact_closedBall (e x)
  obtain ⟨r, hr, h1, h3⟩ : ∃ r, 0 < r ∧ 4 * r < ρ ∧ 4 * r ≤ R₀ := by
    have : 0 < min ρ R₀ := lt_min hρ hR₀
    exact ⟨min ρ R₀ / 8, by linarith, by linarith [min_le_left ρ R₀], by linarith [min_le_right ρ R₀]⟩
  have hK : IsCompact (closedBall (e x) (4 * r)) := hK₀.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall h3)
  have hBρ : closedBall (e x) (4 * r) ⊆ ball (e x) ρ := closedBall_subset_ball h1
  have hBt := hBρ.trans hρt
  have hKa : IsCompact (closedBall a (4 * r)) := by
    refine (hK.image continuous_snd).of_isClosed_subset isClosed_closedBall fun y hy => ⟨((e x).1, y), ?_, rfl⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
    exact ⟨by simp only [sub_self, abs_zero]; linarith, hy⟩
  obtain ⟨η, hη, hηr, hroom⟩ := GX.CauchyTrap.exists_room hstr h1 hKa hr
  have hflip : ∀ y ∈ ball a ρ, |f y - (e x).1| ≤ dist y a := fun y hy => by
    rw [hfa]
    by_cases h : y = a
    · rw [h]; simp
    · exact (hstr y hy a (mem_ball_self hρ) h).le
  have hball : ∀ {p : ℝ × X} {R : ℝ}, p ∈ ball (e x) R ↔ |p.1 - (e x).1| < R ∧ dist p.2 a < R := fun {p R} => GX.CauchyTrap.mem_ball_prod
  have hKM : IsCompact (e.symm '' closedBall (e x) (4 * r)) := hK.image_of_continuousOn (e.continuousOn_symm.mono hBt)
  have hsym : ∀ {p}, p ∈ closedBall (e x) (4 * r) → e.symm p ∈ e.source ∧ e (e.symm p) = p := fun hp => ⟨e.map_target (hBt hp), e.right_inv (hBt hp)⟩
  refine ⟨e.source ∩ e ⁻¹' ball (e x) (η / 4), (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxe, mem_ball_self (by linarith)⟩, _, hKM, fun c T hT hc hV hP hno => ?_⟩
  -- the open box
  set G : Set M := e.source ∩ e ⁻¹' ball (e x) (3 * r) with hG
  have hGo : IsOpen G := e.isOpen_inter_preimage isOpen_ball
  have hGK : G ⊆ e.symm '' closedBall (e x) (4 * r) := fun z hz => ⟨e z, ball_subset_closedBall (ball_subset_ball (by linarith) hz.2), e.left_inv hz.1⟩
  have hcont : ContinuousOn c (Icc 0 T) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
  suffices h : ∀ t ∈ Icc 0 T, c t ∈ G from fun t ht => hGK (h t ht)
  by_contra hcon
  push Not at hcon
  obtain ⟨t', ht', ht'G⟩ := hcon
  have hKc : IsCompact (Icc 0 T ∩ c ⁻¹' Gᶜ) := isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc hGo.isClosed_compl) inter_subset_left
  obtain ⟨t₁, ⟨ht₁, ht₁G⟩, hmin⟩ := hKc.exists_isLeast ⟨t', ht', ht'G⟩
  have h0G : c 0 ∈ G := ⟨hV.1, ball_subset_ball (by linarith) hV.2⟩
  have h0t : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun e => ht₁G (e ▸ h0G)
  have hbelow : ∀ t ∈ Ico 0 t₁, c t ∈ G := fun t ht => by
    by_contra hn; exact absurd (hmin ⟨⟨ht.1, ht.2.le.trans ht₁.2⟩, hn⟩) (not_le.2 ht.2)
  have h1K : c t₁ ∈ e.symm '' closedBall (e x) (4 * r) := by
    haveI : (𝓝[<] t₁).NeBot := inferInstance
    refine hKM.isClosed.mem_of_tendsto (f := c) (b := 𝓝[<] t₁) ((hcont t₁ ht₁).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))) ?_
    · filter_upwards [Ico_mem_nhdsLT h0t] with u hu using ⟨hu.1, hu.2.le.trans ht₁.2⟩
    · filter_upwards [Ico_mem_nhdsLT h0t] with u hu using hGK (hbelow u hu)
  have hbox : ∀ t ∈ Icc 0 t₁, c t ∈ e.source ∧ e (c t) ∈ closedBall (e x) (4 * r) := fun t ht => by
    have : c t ∈ e.symm '' closedBall (e x) (4 * r) := by
      rcases ht.2.eq_or_lt with h | h
      · rw [h]; exact h1K
      · exact hGK (hbelow t ⟨ht.1, h⟩)
    obtain ⟨p, hp, hpe⟩ := this
    rw [← hpe]; exact ⟨(hsym hp).1, by rw [(hsym hp).2]; exact hp⟩
  have i0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, h0t.le⟩
  have i1 : t₁ ∈ Icc 0 t₁ := ⟨h0t.le, le_rfl⟩
  have hsnd : ∀ t ∈ Icc 0 t₁, (e (c t)).2 ∈ ball a ρ := fun t ht => (hball.1 (hBρ (hbox t ht).2)).2
  have hne : ∀ t ∈ Icc 0 t₁, (e (c t)).1 ≠ f (e (c t)).2 := fun t ht h => hno t ⟨ht.1, ht.2.trans ht₁.2⟩ (by
    have := (hgr _ (hBρ (hbox t ht).2)).2 h
    rwa [e.left_inv (hbox t ht).1] at this)
  -- the start is under the graph
  have hstart : (e (c 0)).1 < f (e (c 0)).2 := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne 0 i0)
    have hb := hBρ (hbox 0 i0).2
    have hy := hsnd 0 i0
    have hgb : (f (e (c 0)).2, (e (c 0)).2) ∈ ball (e x) ρ := hball.2 ⟨(hflip _ hy).trans_lt hy, hy⟩
    have := GX.CylindricalCaps.lt_vertical he (e (c 0)).2 hlt fun τ hτ => hρt (GX.SlicePushOff.mem_ball_of_between hgb hb hτ)
    rw [show ((e (c 0)).1, (e (c 0)).2) = e (c 0) from rfl, e.left_inv (hbox 0 i0).1] at this
    exact disjoint_left.1 hs.disjoint hP (hs.mem_future_of_lt this (Or.inl ((hgr _ hgb).2 rfl)))
  -- and stays under it
  have hend : (e (c t₁)).1 < f (e (c t₁)).2 := by
    by_contra hn
    have hec : ContinuousOn (fun t => e (c t)) (Icc 0 t₁) := e.continuousOn.comp (hcont.mono (Icc_subset_Icc_right ht₁.2)) fun t ht => (hbox t ht).1
    have hd : ContinuousOn (fun t => (e (c t)).1 - f (e (c t)).2) (Icc 0 t₁) :=
      (continuous_fst.comp_continuousOn hec).sub (hstr.continuousOn.comp (continuous_snd.comp_continuousOn hec) hsnd)
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc h0t.le hd (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, by linarith [not_lt.1 hn]⟩)
    exact hne t ht (by linarith [show (e (c t)).1 - f (e (c t)).2 = 0 from h0])
  have h4 : C.CausalCurveOn (Causal.chartSource e) c 0 t₁ := Causal.CurveOn.restrict hc le_rfl ht₁.2 le_top fun u hu => (hbox u hu).1
  have h5 := h4.le_of_le le_rfl h0t.le le_rfl
  have h6 := Causal.staticLe.dist_le ((he _ le_rfl _ (C.le_mem_left h5) _ (C.le_mem_right h5)).1.1 h5)
  have m0 := hball.1 (show e (c 0) ∈ ball (e x) (η / 4) from hV.2)
  have k0 := abs_lt.1 m0.1
  have g0 := abs_le.1 (hflip _ (hsnd 0 i0))
  have g1 := abs_le.1 (hflip _ (hsnd t₁ i1))
  have b0 : (e (c 0)).2 ∈ closedBall a (4 * r) := by rw [mem_closedBall]; linarith
  have b1 : (e (c t₁)).2 ∈ closedBall a (4 * r) := by
    have := (hbox t₁ i1).2; rw [mem_closedBall, Prod.dist_eq, max_le_iff] at this; exact this.2
  have hd : dist (e (c 0)).2 (e (c t₁)).2 < r := by
    by_contra hd
    have := hroom _ b0 _ b1 (not_lt.1 hd)
    linarith
  have hda : dist (e (c t₁)).2 a < 2 * r := by
    have := dist_triangle (e (c t₁)).2 (e (c 0)).2 a
    rw [dist_comm (e (c t₁)).2 (e (c 0)).2] at this; linarith
  have hd0 := dist_nonneg (x := (e (c 0)).2) (y := (e (c t₁)).2)
  exact ht₁G ⟨(hbox t₁ i1).1, hball.2 ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩⟩

end Box

section Part

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {S : Set M}

/-- The Causality of record of the spacetime without its interactions. -/
def offC (hP : HasParticleLines A) : Causal.Causality (off A) := (A.restrictOpens (off A)).adsParticleCausality hP.off

theorem offC_record (hP : HasParticleLines A) : (offC hP).toPrecausality = (A.restrictOpens (off A)).precausality := (A.restrictOpens (off A)).adsParticleCausality_toPrecausality hP.off

theorem offC_inputs (hP : HasParticleLines A) (b : Bool) : GX.CauchyReach.LocalInputs (dirC b (offC hP)) := by
  have G := hP.off.localInputs (offC_record hP)
  cases b
  · exact G.dual
  · exact G

theorem offC_curveOver_iff (hP : HasParticleLines A) (b : Bool) {I : Set ℝ} {c : ℝ → off A} :
    CurveOver (dir b ((A.restrictOpens (off A)).IsCurveV (KLe (-1)))) I c ↔ (dirC b (offC hP)).CausalCurveIn ⊤ I c :=
  curveOver_iff (by norm_num) b hP.off.not_isInteraction (offC_record hP)

theorem le_of_offC (hP : HasParticleLines A) (b : Bool) {x y : off A} (h : (dirC b (offC hP)).le ⊤ x y) : (dirC b (leCausality A)).le ⊤ (x : M) y := by
  have key : ∀ x y : off A, (offC hP).le ⊤ x y → (leCausality A).le ⊤ (x : M) y := fun x y h => by
    obtain ⟨c, hc, h0, h1⟩ := ((hP.off.localInputs (offC_record hP)).arc ⊤ le_rfl x y).1.1 h
    have h2 := (dir_of_curveOver true ((offC_curveOver_iff hP true).2 (hc.causalCurveIn_Icc zero_le_one)) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
    exact (le_iff (by norm_num)).2 ⟨_, (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 (IsCurveV.isCurve h2), fun _ _ => trivial, congrArg Subtype.val h0, congrArg Subtype.val h1⟩
  cases b
  · exact key y x h
  · exact key x y h

/-- A causal curve of `M` off the interactions is one of the spacetime without them. -/
theorem offC_le_of_dir (hP : HasParticleLines A) (b : Bool) {γ : ℝ → M} (hγ : dir b (A.IsCurveV (KLe (-1))) γ) (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ off A) :
    ∃ δ : ℝ → off A, (dirC b (offC hP)).CausalCurveOn ⊤ δ 0 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (δ s : M) = γ s := by
  haveI : Nonempty (off A) := ⟨⟨γ 0, h 0 ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨g, hg, hg'⟩ := exists_inverse (A.isIsometricEmbedding_restrictOpens (off A))
  have h1 := hg' b γ hγ fun s hs => ⟨⟨γ s, h s hs⟩, rfl⟩
  refine ⟨g ∘ γ, ((offC_curveOver_iff hP b).1 (curveOver_dir b h1)).curve 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩, fun s hs => ?_⟩
  have := hg ⟨γ s, h s hs⟩
  exact congrArg Subtype.val this

variable (hP : HasParticleLines A) (hV : HasClause A) (hS : IsCauchySurfaceV A S)

include hV hS in
/-- A time-like curve off the interactions does not join two points of the Cauchy surface. -/
theorem offC_achronal (b : Bool) {x y : off A} (hx : (x : M) ∈ S) (hy : (y : M) ∈ S) : ¬ (dirC b (offC hP)).lt ⊤ x y := by
  have key : ∀ x y : off A, (x : M) ∈ S → (y : M) ∈ S → ¬ (offC hP).lt ⊤ x y := by
    intro x y hx hy h
    obtain ⟨z, ⟨γ, hγ, -, h0, h1⟩, hz⟩ := Relation.TransGen.head'_iff.1 ((lt_iff_of_toPrecausality (offC_record hP) ⊤ x y).1 h)
    have hzy : (offC hP).le ⊤ z y := le_of_reflTransGen (offC_record hP) (hz.mono fun _ _ h => h.mono_curves fun _ hc => hc.mono fun _ _ h => KLt.kle h)
    have hγ1 : A.IsCurve (KLe (-1)) (Subtype.val ∘ γ) := (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 (hγ.mono fun _ _ h => KLt.kle h)
    have hxz : (leCausality A).le ⊤ (x : M) z := (le_iff (by norm_num)).2 ⟨_, hγ1, fun _ _ => trivial, congrArg Subtype.val h0, congrArg Subtype.val h1⟩
    have hzS := mem_of_between hV hS hx hy hxz (le_of_offC hP true hzy)
    have hconst : ∀ s ∈ Icc (0 : ℝ) 1, x = γ s := fun s hs => by
      by_contra hne
      exact hS.2.1 _ (hV _ hγ1) (fun _ _ => trivial) (by show (γ 0 : M) ∈ S; rw [h0]; exact hx) (by show (γ 1 : M) ∈ S; rw [h1]; exact hzS)
        ⟨s, hs, fun e => hne (by rw [← h0]; exact (Subtype.ext e).symm)⟩
    exact hP.off.not_isInteraction x (CauchyPrinted.isCurve_klt_const_iff.1 (isCurve_congr hγ hconst))
  cases b
  · exact key y x hy hx
  · exact key x y hx hy

omit hV hS in
include hP in
/-- No time-like curve off the interactions is closed, if no causal curve is. -/
theorem offC_irrefl (hcaus : (leCausality A).IsCausal) {x : off A} : ¬ (offC hP).lt ⊤ x x := by
  intro h
  obtain ⟨z, ⟨γ, hγ, -, h0, h1⟩, hz⟩ := Relation.TransGen.head'_iff.1 ((lt_iff_of_toPrecausality (offC_record hP) ⊤ x x).1 h)
  have hzx := le_of_offC hP true (le_of_reflTransGen (offC_record hP) (hz.mono fun _ _ h => h.mono_curves fun _ hc => hc.mono fun _ _ h => KLt.kle h))
  have hγ1 : A.IsCurve (KLe (-1)) (Subtype.val ∘ γ) := (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 (hγ.mono fun _ _ h => KLt.kle h)
  have hc := (causalCurveIn_iff (A := A) (by norm_num)).2 (InextensibleCurves.isCausalCurveOver_Icc_iff.2 hγ1)
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, x = γ s := fun s hs => by
    have k1 : (leCausality A).le ⊤ (x : M) (γ s) := by have := hc.le_of_le ⟨le_rfl, zero_le_one⟩ hs hs.1; simp only [Function.comp_apply, h0] at this; exact this
    have k2 : (leCausality A).le ⊤ (γ s : M) z := by have := hc.le_of_le hs ⟨zero_le_one, le_rfl⟩ hs.2; simp only [Function.comp_apply, h1] at this; exact this
    exact Subtype.ext (hcaus k1 ((leCausality A).le_trans k2 hzx))
  exact hP.off.not_isInteraction x (CauchyPrinted.isCurve_klt_const_iff.1 (isCurve_congr hγ hconst))

variable [T2Space M] [SecondCountableTopology M]

omit hV hS in
include hP in
/-- A set met once by every inextensible causal curve is closed at every point that is not an interaction. -/
theorem mem_of_mem_closure (hcaus : (leCausality A).IsCausal) (hC : (leCausality A).IsCauchySurface S) {y : M} (hy : y ∈ closure S) (hn : ¬ A.IsInteraction y) : y ∈ S := by
  have hac := hC.isAcausal_of_t1_secondCountable CollisionCauchy.causallyArcConnected
  have G := offC_inputs hP true
  change GX.CauchyReach.LocalInputs (offC hP) at G
  set y' : off A := ⟨y, hn⟩ with hy'
  have hle : ∀ {x z : off A}, (offC hP).le ⊤ x z → (leCausality A).le ⊤ (x : M) z := fun h => le_of_offC hP true h
  have hmeet : ∀ O : Set (off A), IsOpen O → y' ∈ O → ∃ s : off A, (s : M) ∈ S ∧ s ∈ O := fun O hO hyO => by
    obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := mem_closure_iff.1 hy _ ((off A).isOpen.isOpenMap_subtype_val O hO) ⟨y', hyO, rfl⟩
    exact ⟨s, h, hs⟩
  obtain ⟨b, hyb⟩ := G.static.exists_lt y'
  obtain ⟨a, hay⟩ := G.static.dual.exists_lt y'
  change (offC hP).lt ⊤ a y' at hay
  haveI : Nonempty (off A) := ⟨y'⟩
  obtain ⟨c₁, k₁, hc₁0, hc₁1⟩ := (G.arc ⊤ le_rfl a y').2.1 hay
  obtain ⟨c₂, k₂, hc₂0, hc₂1⟩ := (G.arc ⊤ le_rfl y' b).2.1 hyb
  have k₂' : Causal.CurveOn (offC hP).lt ⊤ (fun t => c₂ (1 * t + (-1))) 1 2 := Causal.CurveOn.comp_affine one_pos (by norm_num; exact k₂)
  set c : ℝ → off A := fun t => if t ≤ 1 then c₁ t else c₂ (1 * t + (-1)) with hcdef
  have hc : Causal.CurveOn (offC hP).lt ⊤ c 0 2 := Causal.CurveOn.concat (offC hP).isRelFamily_lt k₁ k₂' zero_le_one one_le_two (by norm_num; rw [hc₁1, hc₂0])
  have hc0 : c 0 = a := by simp [hcdef, hc₁0]
  have hc1 : c 1 = y' := by simp [hcdef, hc₁1]
  have hc2 : c 2 = b := by norm_num [hcdef, hc₂1]
  have hcI : (offC hP).CausalCurveIn ⊤ (Icc 0 2) c := (Causal.Causality.ChronalCurveOn.causalCurveOn hc).causalCurveIn_Icc (by norm_num)
  have h1 := curveOver_comp true (A.isIsometricEmbedding_restrictOpens (off A)) ((offC_curveOver_iff hP true).2 hcI)
  have hcM : (leCausality A).CausalCurveIn ⊤ (Icc 0 2) (Subtype.val ∘ c) := (causalCurveIn_iff (by norm_num)).2 ⟨h1.1, h1.2.1, fun a ha b hb hab => IsCurveV.isCurve (h1.2.2 a ha b hb hab)⟩
  obtain ⟨J, γ, φ, hγ, -, hφm, hφo, hφc⟩ := exists_inextensible_monotone_of_t1_secondCountable hcM
  obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, hqS⟩, -⟩ := hC J γ hγ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hγ0 : γ (φ 0) = a := (hφc 0 h0).trans (congrArg Subtype.val hc0)
  have hγ2 : γ (φ 2) = b := (hφc 2 h2).trans (congrArg Subtype.val hc2)
  rcases lt_or_ge τ (φ 0) with hτ0 | hτ0
  · have hqa : (leCausality A).le ⊤ (γ τ) a := hγ0 ▸ hγ.1.le_of_le hτ (hφm h0) hτ0.le
    obtain ⟨s, hs, has⟩ := hmeet _ ((offC hP).isOpen_lt_right ⊤ a) hay
    have has' : (offC hP).lt ⊤ a s := has
    have h3 := hle ((offC hP).le_of_lt has')
    have hqs := hac _ hqS _ hs ((leCausality A).le_trans hqa h3)
    have e : a = s := Subtype.ext (hcaus h3 (hqs ▸ hqa))
    exact absurd (e ▸ has') (offC_irrefl hP hcaus)
  rcases lt_or_ge (φ 2) τ with hτ2 | hτ2
  · have hbq : (leCausality A).le ⊤ (b : M) (γ τ) := hγ2 ▸ hγ.1.le_of_le (hφm h2) hτ hτ2.le
    obtain ⟨s, hs, hsb⟩ := hmeet _ ((offC hP).isOpen_lt_left ⊤ b) hyb
    have hsb' : (offC hP).lt ⊤ s b := hsb
    have h3 := hle ((offC hP).le_of_lt hsb')
    have hsq := hac _ hs _ hqS ((leCausality A).le_trans h3 hbq)
    have e : s = b := Subtype.ext (hcaus h3 (hsq ▸ hbq))
    exact absurd (e ▸ hsb') (offC_irrefl hP hcaus)
  obtain ⟨t, ht, hφt⟩ : τ ∈ φ '' Icc 0 2 := hφo.out ⟨0, h0, rfl⟩ ⟨2, h2, rfl⟩ ⟨hτ0, hτ2⟩
  have hq : γ τ = c t := hφt ▸ hφc t ht
  rw [hq] at hqS
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hqp : (offC hP).lt ⊤ (c t) y' := by rw [← hc1]; exact Causal.CurveOn.rel_of_lt (offC hP).isRelFamily_lt hc ht.1 ht1 (by norm_num)
    obtain ⟨s, hs, hqs⟩ := hmeet _ ((offC hP).isOpen_lt_right ⊤ (c t)) hqp
    have hqs' : (offC hP).lt ⊤ (c t) s := hqs
    have e : c t = s := Subtype.ext (hac _ hqS _ hs (hle ((offC hP).le_of_lt hqs')))
    exact absurd (e ▸ hqs') (offC_irrefl hP hcaus)
  · rw [hc1] at hqS; exact hqS
  · have hpq : (offC hP).lt ⊤ y' (c t) := by rw [← hc1]; exact Causal.CurveOn.rel_of_lt (offC hP).isRelFamily_lt hc (by norm_num) ht1 ht.2
    obtain ⟨s, hs, hsq⟩ := hmeet _ ((offC hP).isOpen_lt_left ⊤ (c t)) hpq
    have hsq' : (offC hP).lt ⊤ s (c t) := hsq
    have e : s = c t := Subtype.ext (hac _ hs _ hqS (hle ((offC hP).le_of_lt hsq')))
    exact absurd (e ▸ hsq') (offC_irrefl hP hcaus)

include hV hS in
/-- **The two sides of the Cauchy surface**, off the interactions. -/
theorem offC_sided (hM : IsTopologicalManifold 3 M) (hI : HasIsolatedInteractions A) (b : Bool) :
    GX.SlicePushOff.IsSided (dirC b (offC hP)) (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' (reached (!b) A S \ S)) (Subtype.val ⁻¹' (reached b A S \ S)) := by
  have ho : ∀ b, IsOpen (reached b A S \ S) := fun b => isOpen_iff_mem_nhds.2 fun x hx =>
    inter_mem (reached_mem_nhds hV hS hM hI b hx.1 hx.2) (hS.1.1.isOpen_compl.mem_nhds hx.2)
  have hbt : ∀ {b : Bool} {x : M}, x ∈ reached b A S → x ∈ reached (!b) A S → x ∈ S := fun {b x} h1 h2 => by
    obtain ⟨s, hs, h3⟩ := (mem_reached_iff hV b).1 h1
    obtain ⟨s', hs', h4⟩ := (mem_reached_iff hV _).1 h2
    exact mem_of_between_dir hV hS b hs hs' h3 ((dirC_not_le b).1 h4)
  have hlt : ∀ b, (dirC b (offC hP)).Iplus ⊤ (Subtype.val ⁻¹' S) ⊆ Subtype.val ⁻¹' (reached b A S \ S) := fun b y ⟨s, hs, h⟩ =>
    ⟨(mem_reached_iff hV b).2 ⟨s, hs, le_of_offC hP b ((dirC b (offC hP)).le_of_lt h)⟩, fun hy => offC_achronal hP hV hS b hs hy h⟩
  have hcl : ∀ b, Subtype.val ⁻¹' S ⊆ closure (Subtype.val ⁻¹' (reached b A S \ S) : Set (off A)) := fun b x hx =>
    closure_mono (hlt b) ((offC_inputs hP b).static.mem_closure hx)
  have hf : ∀ b, ∀ x y : off A, (dirC b (offC hP)).le ⊤ x y → x ∈ Subtype.val ⁻¹' S ∪ Subtype.val ⁻¹' (reached b A S \ S) → y = x ∨ y ∈ Subtype.val ⁻¹' (reached b A S \ S) := by
    intro b x y h hx
    have hx' : (x : M) ∈ reached b A S := hx.elim (fun h => subset_reached b hV h) fun h => h.1
    obtain ⟨s, hs, h1⟩ := (mem_reached_iff hV b).1 hx'
    have h2 := le_of_offC hP b h
    by_cases hy : (y : M) ∈ S
    · refine Or.inl (Subtype.ext ?_)
      have hxS := mem_of_between_dir hV hS b hs hy h1 h2
      cases b
      · exact eq_of_le hV hS hy hxS h2
      · exact (eq_of_le hV hS hxS hy h2).symm
    · exact Or.inr ⟨(mem_reached_iff hV b).2 ⟨s, hs, (dirC b _).le_trans h1 h2⟩, hy⟩
  have hu : (Subtype.val ⁻¹' (reached (!b) A S \ S) ∪ Subtype.val ⁻¹' S ∪ Subtype.val ⁻¹' (reached b A S \ S) : Set (off A)) = univ := eq_univ_of_forall fun x => by
    by_cases hx : (x : M) ∈ S
    · exact Or.inl (Or.inr hx)
    · rcases reached_or hV hS b x with h | h
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl (Or.inl ⟨h, hx⟩)
  refine ⟨(ho _).preimage continuous_subtype_val, (ho _).preimage continuous_subtype_val, hu ▸ isOpen_univ, disjoint_left.2 fun x h h' => h.2 h', disjoint_left.2 fun x h h' => h'.2 h,
    disjoint_left.2 fun x h h' => h.2 (hbt h'.1 h.1), hcl _, hcl _, hf b, fun x y h hy => ?_⟩
  rcases hf (!b) y x (by cases b <;> exact h) hy with h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1

include hP hV hS in
/-- **A Cauchy surface that is after all the interactions has a neighbourhood without interaction that no causal curve towards the future leaves** (l.2776–2777); with
`b = false`, a Cauchy surface that is before all the interactions, and the past. `S` is not asked to be compact. -/
theorem exists_part (hM : IsTopologicalManifold 3 M) (hI : HasIsolatedInteractions A) (b : Bool) (hafter : ∀ x, A.IsInteraction x → x ∉ reached b A S) :
    ∃ U : Opens M, S ⊆ U ∧ (∀ x ∈ U, ¬ A.IsInteraction x) ∧ ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 0 ∈ U → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := by
  have hSO : ∀ x ∈ S, ¬ A.IsInteraction x := fun x hx h => hafter x h (subset_reached b hV hx)
  have hs := offC_sided hP hV hS hM hI b
  have G := offC_inputs hP b
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set Bad : Set M := {y | ∃ p, A.IsInteraction p ∧ (dirC b (leCausality A)).le ⊤ y p} with hBad
  have hnear : ∀ x ∈ S, Badᶜ ∈ 𝓝 x := by
    intro x hx
    obtain ⟨V, hVx, K, hK, hbox⟩ := exists_box (x := (⟨x, hSO x hx⟩ : off A)) G.static hs hx
    have hKc : IsClosed (Subtype.val '' K : Set M) := (hK.image continuous_subtype_val).isClosed
    refine mem_of_superset ((off A).isOpen.isOpenMap_subtype_val.image_mem_nhds hVx) ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨p, hp, hle⟩
    obtain ⟨γ, hγ, h0, h1⟩ := exists_dir hV b hle
    have hnr : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ reached b A S := fun s hs h => by
      obtain ⟨s', hs', h2⟩ := (mem_reached_iff hV b).1 h
      exact hafter p hp ((mem_reached_iff hV b).2 ⟨s', hs', (dirC b _).le_trans h2 (h1 ▸ le_of_dir b hγ hs i1 hs.2)⟩)
    have hvP : (v : M) ∈ reached (!b) A S \ S := by
      have h2 := hnr 0 i0; rw [h0] at h2
      exact ⟨(reached_or hV hS b _).resolve_left h2, fun h => h2 (subset_reached b hV h)⟩
    have hc := dir_continuousOn b hγ
    have hKt : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' {x | A.IsInteraction x}) :=
      isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc A.isClosed_setOf_isInteraction) inter_subset_left
    obtain ⟨t₁, ⟨ht₁, ht₁I⟩, hmin⟩ := hKt.exists_isLeast ⟨1, i1, by show A.IsInteraction (γ 1); rw [h1]; exact hp⟩
    have h0t : 0 < t₁ := lt_of_le_of_ne ht₁.1 fun e => v.2 (by rw [← e] at ht₁I; have h2 : A.IsInteraction (γ 0) := ht₁I; rw [h0] at h2; exact h2)
    have hin : ∀ t ∈ Ioo 0 t₁, γ t ∈ (Subtype.val '' K : Set M) := by
      intro t ht
      have h2 : dir b (A.IsCurveV (KLe (-1))) fun r => γ (0 + (t - 0) * r) := (curveOver_dir b hγ).2.2 0 i0 t ⟨ht.1.le, ht.2.le.trans ht₁.2⟩ ht.1
      have hr : ∀ r ∈ Icc (0 : ℝ) 1, 0 + (t - 0) * r ∈ Ico 0 t₁ := fun r hr => ⟨by nlinarith [hr.1, ht.1], by nlinarith [hr.2, ht.1, ht.2]⟩
      have hr' : ∀ r ∈ Icc (0 : ℝ) 1, 0 + (t - 0) * r ∈ Icc (0 : ℝ) 1 := fun r h => ⟨(hr r h).1, (hr r h).2.le.trans ht₁.2⟩
      obtain ⟨δ, hδ, hδγ⟩ := offC_le_of_dir hP b h2 fun r h h3 => absurd (hmin ⟨hr' r h, h3⟩) (not_le.2 (hr r h).2)
      have e0 : δ 0 = v := Subtype.ext (by rw [hδγ 0 i0]; simpa using h0)
      have := hbox δ 1 zero_le_one hδ (e0 ▸ hv) (by rw [e0]; exact hvP) (fun r h h3 => hnr _ (hr' r h) (by rw [← hδγ r h]; exact subset_reached b hV h3)) 1 i1
      exact ⟨_, this, by rw [hδγ 1 i1]; congr 1; ring⟩
    haveI : (𝓝[<] t₁).NeBot := inferInstance
    have hlim : γ t₁ ∈ (Subtype.val '' K : Set M) := by
      refine hKc.mem_of_tendsto (f := γ) (b := 𝓝[<] t₁) ((hc t₁ ht₁).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))) ?_
      · filter_upwards [Ioo_mem_nhdsLT h0t] with u hu using ⟨hu.1.le, hu.2.le.trans ht₁.2⟩
      · filter_upwards [Ioo_mem_nhdsLT h0t] with u hu using hin u hu
    obtain ⟨k, -, hk⟩ := hlim
    exact k.2 (by rw [hk]; exact ht₁I)
  -- the future of a neighbourhood
  set O : Set (off A) := Subtype.val ⁻¹' interior Badᶜ with hO
  have hOo : IsOpen O := isOpen_interior.preimage continuous_subtype_val
  refine ⟨⟨Subtype.val '' (dirC b (offC hP)).Iplus ⊤ O, (off A).isOpen.isOpenMap_subtype_val _ (dirC b (offC hP)).isOpen_Iplus⟩, fun x hx => ?_, ?_, ?_⟩
  · set x' : off A := ⟨x, hSO x hx⟩ with hx'
    have h1 : x' ∈ closure ((dirC b (offC hP)).dual.Iplus ⊤ {x'}) := G.static.dual.mem_closure (mem_singleton x')
    obtain ⟨y, hyO, z, hz, hyz⟩ := mem_closure_iff.1 h1 O hOo (mem_interior_iff_mem_nhds.2 (hnear x hx))
    obtain rfl : z = x' := hz
    exact ⟨x', ⟨y, hyO, hyz⟩, rfl⟩
  · rintro _ ⟨z, -, rfl⟩; exact z.2
  · rintro γ hγ ⟨z, ⟨y, hy, hyz⟩, hz⟩ s hs
    have hyz' : (dirC b (leCausality A)).le ⊤ (y : M) (γ 0) := hz ▸ le_of_offC hP b ((dirC b (offC hP)).le_of_lt hyz)
    obtain ⟨δ, hδ, hδγ⟩ := offC_le_of_dir hP b hγ fun r hr h => (interior_subset hy) ⟨_, h, (dirC b _).le_trans hyz' (le_of_dir b hγ i0 hr hr.1)⟩
    refine ⟨δ s, ⟨y, hy, G.pushUp.lt_of_lt_of_le hyz ?_⟩, hδγ s hs⟩
    have e : δ 0 = z := Subtype.ext (by rw [hδγ 0 i0, hz])
    rw [← e]; exact hδ.le_of_le le_rfl hs.1 hs.2

end Part

/-! ## 4. The extensions with no new interaction, and their part after (before) a Cauchy surface -/

section Extension

/-- **An extension of `(M, S)` in which no new interaction appears** (l.2773–2774): a Cauchy embedding `g` (l.2582) in a singular AdS spacetime `Y`, Hausdorff and second
countable, whose singular lines are particles (l.2276) and whose interactions are in the image of `M`. -/
structure IsExtensionNoNew {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] (A : SingularKStructure (-1) M) (S : Set M) (𝒴 : SingularKStructure (-1) Y) (g : M → Y) : Prop where
  spacetime : IsSingularAdSSpacetime Y 𝒴
  countable : SecondCountableTopology Y
  lines : HasParticleLines 𝒴
  emb : A.IsIsometricEmbedding 𝒴 g
  cauchy : IsCauchySurfaceV 𝒴 (g '' S)
  noNew : ∀ y, 𝒴.IsInteraction y → y ∈ range g

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] {A : SingularKStructure (-1) M} {S : Set M} {𝒴 : SingularKStructure (-1) Y} {g : M → Y}

namespace IsExtensionNoNew

theorem t2 (E : IsExtensionNoNew A S 𝒴 g) : T2Space Y := E.spacetime.1.t2Space

theorem clause (E : IsExtensionNoNew A S 𝒴 g) (hV : HasClause A) : HasClause 𝒴 := hasClause_extension hV E.emb E.noNew

theorem isolated (E : IsExtensionNoNew A S 𝒴 g) : HasIsolatedInteractions 𝒴 := E.lines.hasIsolatedInteractions E.spacetime

/-- **The choice of the Cauchy surface does not matter** (`bbsrem:cauchy_embedding_image_cauchy`, l.2585–2594, with interactions): the image of every Cauchy surface of `M` is a
Cauchy surface of `Y`. -/
theorem change (E : IsExtensionNoNew A S 𝒴 g) (hV : HasClause A) (hS : IsCauchySurfaceV A S) {S' : Set M} (hS' : IsCauchySurfaceV A S') : IsExtensionNoNew A S' 𝒴 g := by
  haveI := E.t2
  haveI := E.countable
  have hVY := E.clause hV
  have hcaus := isCausal hVY E.cauchy
  have hC := (isEMorphism E.emb).isCauchySurface_image E.emb.injective hcaus (isCauchySurface_leCausality hV hS) (isCauchySurface_leCausality hVY E.cauchy) (isCauchySurface_leCausality hV hS')
  refine ⟨E.spacetime, E.countable, E.lines, E.emb, isCauchySurfaceV_of hVY hcaus ?_ hC, E.noNew⟩
  have hcl : IsClosed (g '' S') := isClosed_of_closure_subset fun y hy => by
    by_cases hr : y ∈ range g
    · obtain ⟨m, rfl⟩ := hr
      refine mem_image_of_mem g (hS'.1.1.closure_subset (mem_closure_iff.2 fun O hO hm => ?_))
      obtain ⟨_, ⟨o, ho, rfl⟩, s, hs, e⟩ := mem_closure_iff.1 hy _ (E.emb.isOpenEmbedding.isOpenMap O hO) ⟨m, hm, rfl⟩
      exact ⟨o, ho, E.emb.injective e ▸ hs⟩
    · exact mem_of_mem_closure E.lines hcaus hC hy fun h => hr (E.noNew y h)
  obtain ⟨ψ, h1, e, h3⟩ := E.emb
  rw [← e] at hcl ⊢
  exact h3.isSpacelikeSurface_image (fun x _ => h1 ▸ mem_univ x) hS'.1 hcl

/-- A point after a Cauchy surface of `M` and before another one is in `M`. -/
theorem mid (E : IsExtensionNoNew A S 𝒴 g) (hV : HasClause A) (hS : IsCauchySurfaceV A S) {S' : Set M} {b : Bool} (y : Y) (h1 : y ∈ reached b 𝒴 (g '' S)) (h2 : y ∈ reached (!b) 𝒴 (g '' S')) :
    y ∈ range g := by
  haveI := E.t2; haveI := E.countable
  have hVY := E.clause hV
  obtain ⟨_, ⟨s, hs, rfl⟩, h3⟩ := (mem_reached_iff hVY b).1 h1
  obtain ⟨_, ⟨s', hs', rfl⟩, h4⟩ := (mem_reached_iff hVY _).1 h2
  exact mem_range_of_between hV hVY E.emb hS E.cauchy b h3 ((dirC_not_le b).1 h4) ⟨_, rfl⟩ ⟨_, rfl⟩

/-- An extension of an extension is one. -/
theorem comp {X : Type*} [TopologicalSpace X] {𝒳 : SingularKStructure (-1) X} {k : Y → X} (E' : IsExtensionNoNew 𝒴 (g '' S) 𝒳 k) (E : IsExtensionNoNew A S 𝒴 g) :
    IsExtensionNoNew A S 𝒳 (k ∘ g) where
  spacetime := E'.spacetime
  countable := E'.countable
  lines := E'.lines
  emb := E'.emb.comp E.emb
  cauchy := by rw [image_comp]; exact E'.cauchy
  noNew x hx := by
    obtain ⟨y, rfl⟩ := E'.noNew x hx
    obtain ⟨m, rfl⟩ := E.noNew y ((isInteraction_iff_of_embedding E'.emb y).2 hx)
    exact ⟨m, rfl⟩

end IsExtensionNoNew

/-- **The part of an extension `Y` after (before) `S`**, with a map `e` to a spacetime `X` that contains `M` by `i`: an open part `V` that contains the common part `j(W)` and what
is reached from `S`, and nothing else; `e` is an isometric embedding that is `i` on the common part. -/
structure IsSidePiece {W X : Type*} [TopologicalSpace X] (b : Bool) (S : Set M) (j : W → M) (𝒴 : SingularKStructure (-1) Y) (g : M → Y)
    (𝒳 : SingularKStructure (-1) X) (i : M → X) (V : Opens Y) (e : V → X) : Prop where
  emb : (𝒴.restrictOpens V).IsIsometricEmbedding 𝒳 e
  mem_part : ∀ w, g (j w) ∈ V
  mem_reached : ∀ y ∈ reached b 𝒴 (g '' S), y ∈ V
  cases : ∀ y ∈ V, (∃ w, g (j w) = y) ∨ y ∈ reached b 𝒴 (g '' S)
  agree : ∀ (v : V) w, g (j w) = v → e v = i (j w)

/-- What is reached in an extension from `S`, in `M`, is reached in `M`. -/
theorem reached_image [T2Space Y] [SecondCountableTopology Y] (hVA : HasClause A) (hVY : HasClause 𝒴) (hg : A.IsIsometricEmbedding 𝒴 g) (hS : IsCauchySurfaceV A S)
    (hSY : IsCauchySurfaceV 𝒴 (g '' S)) (b : Bool) {m : M} : g m ∈ reached b 𝒴 (g '' S) ↔ m ∈ reached b A S := by
  rw [mem_reached_iff hVY, mem_reached_iff hVA]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩; exact ⟨s, hs, (le_iff_image hVA hVY hg hS hSY b).1 h⟩
  · rintro ⟨s, hs, h⟩; exact ⟨_, ⟨s, hs, rfl⟩, (le_iff_image hVA hVY hg hS hSY b).2 h⟩

/-- A map that is near every point an isometric embedding, and injective, is one. -/
theorem isIsometricEmbedding_of_local [Nonempty Y] {X : Type*} [TopologicalSpace X] {𝒳 : SingularKStructure (-1) X} {φ : Y → X} (hinj : Function.Injective φ)
    (h : ∀ y, ∃ (O : Opens Y) (k : O → X), y ∈ O ∧ (𝒴.restrictOpens O).IsIsometricEmbedding 𝒳 k ∧ ∀ z : O, φ z = k z) : 𝒴.IsIsometricEmbedding 𝒳 φ := by
  have hO : IsOpenEmbedding φ := by
    have hc : Continuous φ := continuous_iff_continuousAt.2 fun y => by
      obtain ⟨O, k, hy, hk, he⟩ := h y
      have h1 : ContinuousAt (φ ∘ (Subtype.val : O → Y)) ⟨y, hy⟩ := by
        rw [show φ ∘ (Subtype.val : O → Y) = k from funext he]; exact hk.isOpenEmbedding.continuous.continuousAt
      exact (O.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, hy⟩)).1 h1
    refine .of_continuous_injective_isOpenMap hc hinj (isOpenMap_iff_nhds_le.2 fun y => ?_)
    obtain ⟨O, k, hy, hk, he⟩ := h y
    intro s hs
    have h1 : k '' ((Subtype.val : O → Y) ⁻¹' (φ ⁻¹' s)) ∈ 𝓝 (k ⟨y, hy⟩) := hk.isOpenEmbedding.isOpenMap.image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds hs)
    rw [← he ⟨y, hy⟩] at h1
    refine mem_of_superset h1 ?_
    rintro _ ⟨z, hz, rfl⟩; rw [← he z]; exact hz
  refine ⟨hO.toOpenPartialHomeomorph φ, hO.toOpenPartialHomeomorph_source, hO.toOpenPartialHomeomorph_apply, isIso_of_locally_eqOn fun y _ => ?_⟩
  obtain ⟨O, k, hy, ⟨ψ, h1, h2, h3⟩, he⟩ := h y
  have hne : Nonempty O := ⟨⟨y, hy⟩⟩
  refine ⟨(O.openPartialHomeomorphSubtypeCoe hne).symm.trans ψ, ?_, fun z hz => ?_, (𝒴.isIso_restrictOpens_incl O hne).symm.trans h3⟩
  · rw [OpenPartialHomeomorph.trans_source, h1, preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source, O.openPartialHomeomorphSubtypeCoe_target]; exact hy
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, O.openPartialHomeomorphSubtypeCoe_target] at hz
    have hl := (O.openPartialHomeomorphSubtypeCoe hne).left_inv (x := ⟨z, hz.1⟩) (by rw [O.openPartialHomeomorphSubtypeCoe_source]; trivial)
    rw [O.openPartialHomeomorphSubtypeCoe_coe] at hl
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply, h2]
    exact (he ⟨z, hz.1⟩).trans (congrArg k hl.symm)

variable {X W W' : Type*} [TopologicalSpace X] {S' : Set M} {𝒳 : SingularKStructure (-1) X} {i : M → X} {j : W → M} {j' : W' → M} {b : Bool} {V V' : Opens Y} {e : V → X} {e' : V' → X}

/-- A point of the part sent in `M` was there. -/
theorem IsSidePiece.eq_of_eq (P : IsSidePiece b S j 𝒴 g 𝒳 i V e) (hVA : HasClause A) (hS : IsCauchySurfaceV A S) (EY : IsExtensionNoNew A S 𝒴 g) (EX : IsExtensionNoNew A S 𝒳 i)
    (hSj : S ⊆ range j) (hr : reached b A S ⊆ range j) {v : V} : (e v ∈ reached b 𝒳 (i '' S) ∨ (v : Y) ∈ range (g ∘ j)) ∧ ∀ m, e v = i m → (v : Y) = g m := by
  haveI := EY.t2; haveI := EY.countable; haveI := EX.t2; haveI := EX.countable
  haveI : Nonempty V := ⟨v⟩
  have hVY := EY.clause hVA
  have hVX := EX.clause hVA
  have hv : e v ∈ reached b 𝒳 (i '' S) ∨ (v : Y) ∈ range (g ∘ j) := by
    rcases P.cases v v.2 with h | ⟨γ, hγ, ⟨s, hs, h0⟩, h1⟩
    · exact Or.inr h
    left
    obtain ⟨k, hk, hk'⟩ := exists_inverse (𝒴.isIsometricEmbedding_restrictOpens V)
    have h2 := dir_comp b P.emb (hk' b γ hγ fun s' hs' => ⟨⟨γ s', P.mem_reached _ ((mem_reached_iff hVY b).2 ⟨γ 0, h0 ▸ ⟨s, hs, rfl⟩, le_of_dir b hγ ⟨le_rfl, zero_le_one⟩ hs' hs'.1⟩)⟩, rfl⟩)
    obtain ⟨w, rfl⟩ := hSj hs
    refine ⟨_, h2, ?_, ?_⟩
    · have h3 : k (γ 0) = ⟨g (j w), P.mem_part w⟩ := by rw [← h0]; exact hk ⟨g (j w), P.mem_part w⟩
      show e (k (γ 0)) ∈ _
      rw [h3, P.agree _ w rfl]; exact ⟨_, hs, rfl⟩
    · show e (k (γ 1)) = e v
      rw [h1]; exact congrArg e (hk v)
  refine ⟨hv, fun m hm => ?_⟩
  have hmj : m ∈ range j := by
    rcases hv with h | ⟨w, hw⟩
    · exact hr ((reached_image hVA hVX EX.emb hS EX.cauchy b).1 (hm ▸ h))
    · exact ⟨w, EX.emb.injective ((P.agree v w hw).symm.trans hm)⟩
  obtain ⟨w, rfl⟩ := hmj
  have := P.emb.injective (hm.trans (P.agree ⟨g (j w), P.mem_part w⟩ w rfl).symm)
  exact congrArg Subtype.val this

/-- **The two parts and `M` give a map from `Y`**: an extension with a map of its part after `S` and of its part before `S'` embeds in `X`, over `M`. -/
theorem exists_embedding [Nonempty Y] (P : IsSidePiece b S j 𝒴 g 𝒳 i V e) (P' : IsSidePiece (!b) S' j' 𝒴 g 𝒳 i V' e') (hVA : HasClause A) (hS : IsCauchySurfaceV A S) (hS' : IsCauchySurfaceV A S')
    (EY : IsExtensionNoNew A S 𝒴 g) (EY' : IsExtensionNoNew A S' 𝒴 g) (EX : IsExtensionNoNew A S 𝒳 i) (EX' : IsExtensionNoNew A S' 𝒳 i)
    (hSj : S ⊆ range j) (hr : reached b A S ⊆ range j) (hSj' : S' ⊆ range j') (hr' : reached (!b) A S' ⊆ range j') :
    ∃ φ : Y → X, 𝒴.IsIsometricEmbedding 𝒳 φ ∧ φ ∘ g = i := by
  classical
  haveI := EY.t2; haveI := EY.countable; haveI := EX.t2; haveI := EX.countable
  have hVY := EY.clause hVA
  have hVX := EX.clause hVA
  have F := fun v => P.eq_of_eq hVA hS EY EX hSj hr (v := v)
  have F' := fun v => P'.eq_of_eq hVA hS' EY' EX' hSj' hr' (v := v)
  have hR : ∀ (v : V) m, g m = v → e v = i m := fun v m hm => by
    have : m ∈ range j := by
      rcases P.cases v v.2 with ⟨w, hw⟩ | h
      · exact ⟨w, EY.emb.injective (hw.trans hm.symm)⟩
      · exact hr ((reached_image hVA hVY EY.emb hS EY.cauchy b).1 (hm ▸ h))
    obtain ⟨w, rfl⟩ := this
    exact P.agree v w hm
  have hR' : ∀ (v : V') m, g m = v → e' v = i m := fun v m hm => by
    have : m ∈ range j' := by
      rcases P'.cases v v.2 with ⟨w, hw⟩ | h
      · exact ⟨w, EY.emb.injective (hw.trans hm.symm)⟩
      · exact hr' ((reached_image hVA hVY EY'.emb hS' EY'.cauchy (!b)).1 (hm ▸ h))
    obtain ⟨w, rfl⟩ := this
    exact P'.agree v w hm
  have cov : ∀ y, y ∈ range g ∨ y ∈ V ∨ y ∈ V' := fun y => by
    by_contra hn
    push Not at hn
    have h1 := (reached_or hVY EY.cauchy b y).resolve_left fun h => hn.2.1 (P.mem_reached y h)
    have h2 := (reached_or hVY EY'.cauchy b y).resolve_right fun h => hn.2.2 (P'.mem_reached y h)
    obtain ⟨_, ⟨s, hs, rfl⟩, h3⟩ := (mem_reached_iff hVY b).1 h2
    obtain ⟨_, ⟨s', hs', rfl⟩, h4⟩ := (mem_reached_iff hVY _).1 h1
    exact hn.1 (mem_range_of_between hVA hVY EY.emb hS EY.cauchy b h3 ((dirC_not_le b).1 h4) ⟨_, rfl⟩ ⟨_, rfl⟩)
  let φ : Y → X := fun y => if h : y ∈ range g then i h.choose else if h' : y ∈ V then e ⟨y, h'⟩ else if h'' : y ∈ V' then e' ⟨y, h''⟩ else i (Classical.choice (by
    rcases cov y with h | h | h
    exacts [⟨h.choose⟩, absurd h h', absurd h h'']))
  have φg : ∀ m, φ (g m) = i m := fun m => by
    have h : g m ∈ range g := ⟨m, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h, EY.emb.injective h.choose_spec]
  have φV : ∀ v : V, φ v = e v := fun v => by
    by_cases h : (v : Y) ∈ range g
    · obtain ⟨m, hm⟩ := h
      rw [hR v m hm, ← hm, φg]
    · show dite _ _ _ = _
      rw [dif_neg h, dif_pos v.2]
  have φV' : ∀ v : V', φ v = e' v := fun v => by
    by_cases h : (v : Y) ∈ range g
    · obtain ⟨m, hm⟩ := h
      rw [hR' v m hm, ← hm, φg]
    · have h1 : (v : Y) ∉ V := fun h1 => h (by
        rcases P.cases v h1 with ⟨w, hw⟩ | h2
        · exact ⟨_, hw⟩
        rcases P'.cases v v.2 with ⟨w, hw⟩ | h3
        · exact ⟨_, hw⟩
        exact EY.mid hVA hS v h2 h3)
      show dite _ _ _ = _
      rw [dif_neg h, dif_neg h1, dif_pos v.2]
  have cross : ∀ (v : V) (v' : V'), e v = e' v' → (v : Y) = v' := fun v v' h => by
    have key : ∀ m, e v = i m → (v : Y) = v' := fun m hm => ((F v).2 m hm).trans ((F' v').2 m (h ▸ hm)).symm
    rcases (F v).1 with h1 | ⟨w, hw⟩
    swap
    · exact key _ (P.agree v w hw)
    rcases (F' v').1 with h2 | ⟨w, hw⟩
    swap
    · exact key _ (h.trans (P'.agree v' w hw))
    obtain ⟨m, hm⟩ := EX.mid hVA hS _ h1 (h ▸ h2)
    exact key m hm.symm
  refine ⟨φ, isIsometricEmbedding_of_local (fun y y' h => ?_) fun y => ?_, funext φg⟩
  · rcases cov y with ⟨m, rfl⟩ | hy | hy <;> rcases cov y' with ⟨m', rfl⟩ | hy' | hy'
    · rw [φg, φg] at h; rw [EX.emb.injective h]
    · rw [φg, φV ⟨y', hy'⟩] at h; exact ((F _).2 m h.symm).symm
    · rw [φg, φV' ⟨y', hy'⟩] at h; exact ((F' _).2 m h.symm).symm
    · rw [φg, φV ⟨y, hy⟩] at h; exact (F _).2 m' h
    · rw [φV ⟨y, hy⟩, φV ⟨y', hy'⟩] at h; exact congrArg Subtype.val (P.emb.injective h)
    · rw [φV ⟨y, hy⟩, φV' ⟨y', hy'⟩] at h; exact cross _ _ h
    · rw [φg, φV' ⟨y, hy⟩] at h; exact (F' _).2 m' h
    · rw [φV' ⟨y, hy⟩, φV ⟨y', hy'⟩] at h; exact (cross _ _ h.symm).symm
    · rw [φV' ⟨y, hy⟩, φV' ⟨y', hy'⟩] at h; exact congrArg Subtype.val (P'.emb.injective h)
  · rcases cov y with hy | hy | hy
    · obtain ⟨k, k1, k2⟩ := EY.emb.exists_range_comp EX.emb
      refine ⟨EY.emb.rangeOpens, k, hy, k1, ?_⟩
      rintro ⟨_, m, rfl⟩
      rw [k2]; exact φg m
    · exact ⟨V, e, hy, P.emb, φV⟩
    · exact ⟨V', e', hy, P'.emb, φV'⟩

end Extension

/-! ## 5. The greatest extension -/

section Data

universe u

variable {M W N Y : Type u} [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace N] [TopologicalSpace Y] {b : Bool} {A : SingularKStructure (-1) M} {S : Set M}
  {Q : SingularKStructure (-1) W} {j : W → M} {C : Causal.Causality W} {B : SingularKStructure (-1) N} {D : Causal.Causality N} {f : W → N}
  {𝒴 : SingularKStructure (-1) Y} {g : M → Y} [T2Space N] [SecondCountableTopology N]

omit [T2Space N] [SecondCountableTopology N] [TopologicalSpace Y] in
/-- **The maximal extension of a spacetime of particles** (l.2654–2657), `S` compact or not. -/
theorem exists_maximal [T2Space M] [SecondCountableTopology M] {C : Causal.Causality M} (hA : A.IsParticleStructure) (hS : A.IsCauchySurfaceFor C S) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N) (B : SingularKStructure (-1) N) (D : Causal.Causality N) (f : M → N),
      B.IsParticleStructure ∧ A.IsCauchyEmbeddingFor B C D f S ∧ B.IsMaximalCauchy D (f '' S) := by
  obtain ⟨N, _, B, D, f, h1, h2, h3⟩ := exists_maximal_cauchyEmbedding_causalTargets (hA.causalExtensionTargets_of_isCauchySurfaceFor hS) hS
  haveI := h1.1.1
  haveI := h1.1.2.1
  exact ⟨N, _, inferInstance, inferInstance, B, D, f, h1.1.2.2, h2, isMaximalCauchy_iff_isMaximalFor_causal.2 h3⟩

omit [T2Space N] [SecondCountableTopology N] [TopologicalSpace Y] in
/-- The data of an extension with a maximal extension of `(U, S)`: `exists_data_maximal`, `S` compact or not. -/
theorem exists_data [T2Space M] [SecondCountableTopology M] (b : Bool) (hM : IsTopologicalManifold 3 M) (hI : HasIsolatedInteractions A) (hV : HasClause A)
    (hS : IsCauchySurfaceV A S) (hne : S.Nonempty) {U : Opens M} (hSU : S ⊆ U) (hU : (A.restrictOpens U).IsParticleStructure)
    (hstay : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 0 ∈ U → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N) (B : SingularKStructure (-1) N) (D : Causal.Causality N) (f : U → N),
      IsExtensionData b A S (A.restrictOpens U) Subtype.val ((A.restrictOpens U).adsParticleCausality hU) B D f ∧ B.IsMaximalCauchy D (f '' (Subtype.val ⁻¹' S)) := by
  haveI : Nonempty U := let ⟨s, hs⟩ := hne; ⟨⟨s, hSU hs⟩⟩
  have hj := A.isIsometricEmbedding_restrictOpens U
  have hr : range (Subtype.val : U → M) = U := Subtype.range_coe
  have hstay' : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 0 ∈ range (Subtype.val : U → M) → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range (Subtype.val : U → M) := by rwa [hr]
  have hC := (A.restrictOpens U).adsParticleCausality_toPrecausality hU
  have hSC := (isCauchySurfaceV_iff (by norm_num) hU.not_isInteraction hC).1 (isCauchySurfaceV_part hV hS hj (hr.symm ▸ hSU) b hstay')
  obtain ⟨N, _, _, _, B, D, f, h1, h2, h3⟩ := exists_maximal hU hSC
  exact ⟨N, _, inferInstance, inferInstance, B, D, f, .of hM hI hV hS hne hj (hr.symm ▸ hSU) hstay' hC h1 h2.1 h2.2.2, h3⟩

/-- **The part of an extension `Y` after `S` goes in the maximal extension `N` of `(U, S)`**, and its values are in `N⁺`: it is a spacetime of particles that extends `(U, S)`, so
it has a maximal extension, which is `N`. -/
theorem exists_sidePiece [T2Space M] [SecondCountableTopology M] (h : IsExtensionData b A S Q j C B D f) (hm : B.IsMaximalCauchy D (f '' (j ⁻¹' S))) (hV : HasClause A)
    (E : IsExtensionNoNew A S 𝒴 g) : ∃ (V : Opens Y) (k : V → h.ahead), (𝒴.restrictOpens V).IsIsometricEmbedding (B.restrictOpens h.ahead) k ∧ (∀ w, g (j w) ∈ V) ∧
      (∀ y ∈ reached b 𝒴 (g '' S), y ∈ V) ∧ (∀ y ∈ V, (∃ w, g (j w) = y) ∨ y ∈ reached b 𝒴 (g '' S)) ∧ ∀ (v : V) w, g (j w) = v → k v = h.toAhead w := by
  haveI := E.t2; haveI := E.countable
  have hVY := E.clause hV
  have hS := h.cauchy
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hgj := E.emb.comp h.part
  have hr : reached b A S ⊆ range j := fun m hm => h.mem_of_reached hm
  -- the part
  set V : Opens Y := ⟨range (g ∘ j) ∪ (reached (!b) 𝒴 (g '' S))ᶜ, hgj.isOpenEmbedding.isOpen_range.union (isClosed_reached hVY E.cauchy E.spacetime.1 E.isolated (!b)).isOpen_compl⟩ with hVdef
  have c1 : ∀ w, g (j w) ∈ V := fun w => Or.inl ⟨w, rfl⟩
  have c3 : ∀ y ∈ V, (∃ w, g (j w) = y) ∨ y ∈ reached b 𝒴 (g '' S) := fun y hy => hy.elim Or.inl fun h => Or.inr ((reached_or hVY E.cauchy b y).resolve_right h)
  have c2 : ∀ y ∈ reached b 𝒴 (g '' S), y ∈ V := fun y hy => by
    by_cases h1 : y ∈ reached (!b) 𝒴 (g '' S)
    · obtain ⟨m, rfl⟩ := E.mid hV hS y hy h1
      obtain ⟨w, rfl⟩ := hr ((reached_image hV hVY E.emb hS E.cauchy b).1 hy)
      exact c1 w
    · exact Or.inr h1
  have hSV : g '' S ⊆ V := by rintro _ ⟨s, hs, rfl⟩; obtain ⟨w, rfl⟩ := h.subset hs; exact c1 w
  haveI : Nonempty V := let ⟨s, hs⟩ := h.nonempty; ⟨⟨g s, hSV ⟨s, hs, rfl⟩⟩⟩
  have hval := 𝒴.isIsometricEmbedding_restrictOpens V
  have hrV : range (Subtype.val : V → Y) = V := Subtype.range_coe
  have hstay : ∀ γ, dir b (𝒴.IsCurveV (KLe (-1))) γ → γ 0 ∈ V → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V := by
    intro γ hγ h0 s hs
    have h01 := le_of_dir b hγ i0 hs hs.1
    rcases c3 _ h0 with ⟨w, hw⟩ | h0
    · rcases reached_or hVY E.cauchy b (γ s) with h1 | h1
      · exact c2 _ h1
      · obtain ⟨_, ⟨s', hs', rfl⟩, h2⟩ := (mem_reached_iff hVY _).1 h1
        obtain ⟨m, hm⟩ := mem_range_of_between hV hVY E.emb hS E.cauchy b h01 ((dirC_not_le b).1 h2) (hw ▸ ⟨_, rfl⟩) ⟨_, rfl⟩
        rw [← hw, ← hm, le_iff_image hV hVY E.emb hS E.cauchy b] at h01
        obtain ⟨δ, hδ, d0, d1⟩ := exists_dir hV b h01
        obtain ⟨w', hw'⟩ := h.stay δ hδ (d0 ▸ ⟨w, rfl⟩) 1 i1
        exact Or.inl ⟨w', by show g (j w') = _; rw [hw', d1, hm]⟩
    · obtain ⟨s', hs', h2⟩ := (mem_reached_iff hVY b).1 h0
      exact c2 _ ((mem_reached_iff hVY b).2 ⟨s', hs', (dirC b _).le_trans h2 h01⟩)
  have hno : ∀ y ∈ V, ¬ 𝒴.IsInteraction y := fun y hy hi => by
    obtain ⟨m, rfl⟩ := E.noNew y hi
    have hm : m ∈ range j := by
      rcases c3 _ hy with ⟨w, hw⟩ | h1
      · exact ⟨w, E.emb.injective hw⟩
      · exact hr ((reached_image hV hVY E.emb hS E.cauchy b).1 h1)
    exact h.noInteraction hm ((isInteraction_iff_of_embedding E.emb m).2 hi)
  have hVp := E.lines.restrictOpens hno
  have hCV := (𝒴.restrictOpens V).adsParticleCausality_toPrecausality hVp
  have hSC := (isCauchySurfaceV_iff (by norm_num) hVp.not_isInteraction hCV).1
    (isCauchySurfaceV_part hVY E.cauchy hval (hrV.symm ▸ hSV) b (by rw [hrV]; exact hstay))
  -- `U` in it
  have hq := hgj.codRestrict V c1
  set q : W → V := Set.codRestrict (g ∘ j) V c1 with hqdef
  have hqS : q '' (j ⁻¹' S) = Subtype.val ⁻¹' (g '' S) := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨_, hw, rfl⟩
    · rintro ⟨s, hs, hsv⟩
      obtain ⟨w, rfl⟩ := h.subset hs
      exact ⟨w, hs, Subtype.ext hsv⟩
  obtain ⟨N', _, _, _, B', D', i', h2, h4, h5⟩ := exists_maximal hVp hSC
  haveI := h.part.isOpenEmbedding.isEmbedding.secondCountableTopology
  have h6 : Q.IsCauchyEmbeddingFor B' C D' (i' ∘ q) (j ⁻¹' S) := ⟨h4.1.comp hq, h.embedding.2.1, by rw [image_comp, hqS]; exact h4.2.2⟩
  obtain ⟨φ, φ1, φ2, -⟩ := maximal_extension_unique h2.isSingularAdSSpacetime h2 h.particles.isSingularAdSSpacetime h.particles h6 h.embedding (by rw [image_comp, hqS]; exact h5) hm
  have hφ : B'.IsIsometricEmbedding B φ := ⟨φ.toOpenPartialHomeomorph, by simp, rfl, φ1⟩
  have hk := hφ.comp h4.1
  have hkq : ∀ w, φ (i' (q w)) = f w := fun w => congrFun φ2 w
  have hah : ∀ v : V, φ (i' v) ∈ h.ahead := fun v => by
    rcases c3 v v.2 with ⟨w, hw⟩ | ⟨γ, hγ, ⟨s, hs, g0⟩, g1⟩
    · rw [show v = q w from Subtype.ext hw.symm, hkq]; exact h.mem_ahead w
    · obtain ⟨w, rfl⟩ := h.subset hs
      obtain ⟨l, hl, hl'⟩ := exists_inverse hval
      have hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V := hstay γ hγ (g0 ▸ c1 w)
      have h7 := h.le_of_curve (dir_comp b hk (hl' b γ hγ fun s hs => ⟨⟨γ s, hγV s hs⟩, rfl⟩))
      have e0 : l (γ 0) = q w := by rw [← g0]; exact hl (q w)
      have e1 : l (γ 1) = v := by rw [g1]; exact hl v
      change (dirC b D).le ⊤ (φ (i' (l (γ 0)))) (φ (i' (l (γ 1)))) at h7
      rw [e0, e1, hkq] at h7
      refine h.surf_union_subset ?_
      rcases h.sides.2.future _ _ h7 (Or.inl ⟨w, hs, rfl⟩) with h8 | h8
      · exact Or.inl ⟨w, hs, h8.symm⟩
      · exact Or.inr h8
  refine ⟨V, Set.codRestrict (φ ∘ i') h.ahead hah, hk.codRestrict _ hah, c1, c2, c3, fun v w hw => Subtype.ext ?_⟩
  show φ (i' v) = f w
  rw [show v = q w from Subtype.ext hw.symm, hkq]

omit [TopologicalSpace Y] in
/-- **The extension `X` after (before) `S` is an extension with no new interaction.** -/
theorem isExtensionNoNew_of_data [SecondCountableTopology M] (h : IsExtensionData b A S Q j C B D f) (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) :
    IsExtensionNoNew A S h.str h.fromM := by
  haveI := hM.1.t2Space
  have E := h.isExtension
  refine ⟨E.spacetime hM, E.countable inferInstance, fun z hz hn => ?_, h.emb₁, E.cauchy, fun z hz => ?_⟩
  · rcases h.cover.ge (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact exists_line_image h.emb₁ hP hz hn
    · exact exists_line_image h.emb₂ (.of_particles h.particles.restrictOpens) hz hn
  · obtain ⟨x, -, rfl⟩ := (E.interactions z).1 hz; exact ⟨x, rfl⟩

omit [TopologicalSpace Y] in
/-- **The data for the other side are kept**, no order being asked between `S` and `S'` (compare `IsExtensionData.other`). -/
theorem other_any [SecondCountableTopology M] {W' N' : Type u} [TopologicalSpace W'] [TopologicalSpace N'] {S' : Set M} {Q' : SingularKStructure (-1) W'} {j' : W' → M}
    {C' : Causal.Causality W'} {B' : SingularKStructure (-1) N'} {D' : Causal.Causality N'} {f' : W' → N'} (h : IsExtensionData b A S Q j C B D f)
    (h' : IsExtensionData (!b) A S' Q' j' C' B' D' f') (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (hV : HasClause A) :
    IsExtensionData (!b) h.str (h.fromM '' S') Q' (h.fromM ∘ j') C' B' D' f' := by
  have E := (isExtensionNoNew_of_data h hM hP).change hV h.cauchy h'.cauchy
  haveI := E.t2; haveI := E.countable
  refine ⟨E.cauchy, h'.nonempty.image _, h.emb₁.comp h'.part, ?_, ?_, isClosed_reached (E.clause hV) E.cauchy E.spacetime.1 E.isolated (!b), h'.particles, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, rfl⟩ := h'.subset hx
    exact ⟨w, rfl⟩
  · rintro γ hγ ⟨w, hw⟩ s hs
    have hm := h.mem_of_start hγ (hw ▸ mem_range_self (j' w))
    obtain ⟨g, hg, hg'⟩ := exists_inverse h.emb₁
    have e : g (γ 0) = j' w := by rw [← hw]; exact hg _
    obtain ⟨w', hw'⟩ := h'.stay _ (hg' _ γ hγ hm) (show g (γ 0) ∈ range j' from e ▸ mem_range_self w) s hs
    obtain ⟨x, hx⟩ := hm s hs
    refine ⟨w', ?_⟩
    have e' : j' w' = g (γ s) := hw'
    show h.fromM (j' w') = γ s
    rw [e', ← hx, hg]
  · have e : h.fromM ∘ j' ⁻¹' (h.fromM '' S') = j' ⁻¹' S' := by rw [preimage_comp, preimage_image_eq _ h.emb₁.injective]
    rw [e]; exact h'.embedding

end Data

section Main

universe u v

/-- Two isometric embeddings of an extension `Y` that agree on `M` are equal: `M` has a Cauchy surface after all the interactions and one before them, `Y` has no new
interaction. -/
theorem embedding_unique {M Y : Type*} {X : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace X] [T2Space X] {A : SingularKStructure (-1) M} {S₁ S₂ : Set M}
    {𝒴 : SingularKStructure (-1) Y} {𝒳 : SingularKStructure (-1) X} {g : M → Y} {φ φ' : Y → X} (hV : HasClause A) (hS₂ : IsCauchySurfaceV A S₂) (hS₁ : IsCauchySurfaceV A S₁)
    (h₁ : ∀ x, A.IsInteraction x → x ∉ reached false A S₁) (h₂ : ∀ x, A.IsInteraction x → x ∉ reached true A S₂)
    (E₁ : IsExtensionNoNew A S₁ 𝒴 g) (E₂ : IsExtensionNoNew A S₂ 𝒴 g) (hφ : 𝒴.IsIsometricEmbedding 𝒳 φ) (hφ' : 𝒴.IsIsometricEmbedding 𝒳 φ') (he : φ ∘ g = φ' ∘ g) : φ = φ' := by
  haveI := E₁.t2; haveI := E₁.countable
  have hVY := E₁.clause hV
  have key : ∀ (b : Bool) {S : Set M}, IsCauchySurfaceV A S → (∀ x, A.IsInteraction x → x ∉ reached b A S) → IsExtensionNoNew A S 𝒴 g → ∀ y ∈ reached b 𝒴 (g '' S), φ y = φ' y := by
    intro b S hS hint E y hy
    obtain ⟨U, hSU, hU, hstay⟩ := exists_part E.lines hVY E.cauchy E.spacetime.1 E.isolated b fun z hz h => by
      obtain ⟨m, rfl⟩ := E.noNew z hz
      exact hint m ((isInteraction_iff_of_embedding E.emb m).2 hz) ((reached_image hV hVY E.emb hS E.cauchy b).1 h)
    have hyU : y ∈ U := by obtain ⟨γ, hγ, h0, rfl⟩ := hy; exact hstay γ hγ (hSU h0) 1 ⟨zero_le_one, le_rfl⟩
    haveI : Nonempty U := ⟨⟨y, hyU⟩⟩
    have hr : range (Subtype.val : U → Y) = U := Subtype.range_coe
    have hUp := E.lines.restrictOpens hU
    have hval := 𝒴.isIsometricEmbedding_restrictOpens U
    have hSC := (isCauchySurfaceV_iff (by norm_num) hUp.not_isInteraction ((𝒴.restrictOpens U).adsParticleCausality_toPrecausality hUp)).1
      (isCauchySurfaceV_part hVY E.cauchy hval (hr.symm ▸ hSU) b (by rw [hr]; exact hstay))
    have := (hφ.comp hval).eq_of_eqOn_isCauchySurfaceFor hUp (hφ'.comp hval) hSC (by rintro z ⟨s, -, hs⟩; show φ z = φ' z; rw [← hs]; exact congrFun he s)
    exact congrFun this ⟨y, hyU⟩
  funext y
  rcases reached_or hVY E₂.cauchy true y with h | h
  · exact key true hS₂ h₂ E₂ y h
  rcases reached_or hVY E₁.cauchy true y with h' | h'
  · obtain ⟨m, rfl⟩ := E₁.mid hV hS₁ (b := true) y h' h
    exact congrFun he m
  · exact key false hS₁ h₁ E₁ y h'

/-- **Maximal among the extensions with no new interaction** (l.2650–2652, l.2773–2774): `(X, T)` is maximal if every Cauchy embedding of it in a spacetime with no other interaction
is onto. -/
def IsMaximalNoNew {X : Type u} [TopologicalSpace X] (𝒳 : SingularKStructure (-1) X) (T : Set X) : Prop :=
  ∀ (Y : Type u) (_ : TopologicalSpace Y) (𝒴 : SingularKStructure (-1) Y) (k : X → Y), IsExtensionNoNew 𝒳 T 𝒴 k → Function.Surjective k

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {S₁ S₂ : Set M}

/-- **The greatest extension with no new interaction** (l.2773–2779). `M` is a singular AdS spacetime, with interactions, its lines being particles; `S₁` and `S₂` are Cauchy
surfaces, compact or not, no interaction is on `S₁` or before it, none is on `S₂` or after it. There is an extension `X` of `M` with no new interaction such that every extension `Y` of `M` with
no new interaction, for any Cauchy surface `S` of `M`, embeds in `X` over `M`, in one way, as a Cauchy embedding. -/
theorem exists_greatest [Nonempty M] [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (hV : HasClause A)
    (hS₁ : IsCauchySurfaceV A S₁) (hS₂ : IsCauchySurfaceV A S₂) (h₁ : ∀ x, A.IsInteraction x → x ∉ reached false A S₁)
    (h₂ : ∀ x, A.IsInteraction x → x ∉ reached true A S₂) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (𝒳 : SingularKStructure (-1) X) (i : M → X), IsExtensionNoNew A S₁ 𝒳 i ∧ IsExtensionNoNew A S₂ 𝒳 i ∧
      ∀ (Y : Type u) (_ : TopologicalSpace Y) (𝒴 : SingularKStructure (-1) Y) (g : M → Y) (S : Set M), IsCauchySurfaceV A S → IsExtensionNoNew A S 𝒴 g →
        ∃ φ : Y → X, IsExtensionNoNew 𝒴 (g '' S) 𝒳 φ ∧ φ ∘ g = i ∧ ∀ φ' : Y → X, 𝒴.IsIsometricEmbedding 𝒳 φ' → φ' ∘ g = i → φ' = φ := by
  haveI := hM.1.t2Space
  have hI := hP.hasIsolatedInteractions hM
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hne : ∀ {S}, IsCauchySurfaceV A S → S.Nonempty := fun hS => by
    rcases before_or_after hV hS x₀ with ⟨s, hs, -⟩ | ⟨s, hs, -⟩ <;> exact ⟨s, hs⟩
  obtain ⟨U₂, u1, u2, u3⟩ := exists_part hP hV hS₂ hM.1 hI true h₂
  obtain ⟨U₁, v1, v2, v3⟩ := exists_part hP hV hS₁ hM.1 hI false h₁
  obtain ⟨N₂, _, _, _, B₂, D₂, f₂, h, m₂⟩ := exists_data true hM.1 hI hV hS₂ (hne hS₂) u1 (hP.restrictOpens u2) u3
  obtain ⟨N₁, _, _, _, B₁, D₁, f₁, h', m₁⟩ := exists_data false hM.1 hI hV hS₁ (hne hS₁) v1 (hP.restrictOpens v2) v3
  have h'' := other_any h h' hM hP hV
  have F := isExtensionNoNew_of_data h hM hP
  haveI := F.countable; haveI := F.t2
  have G := isExtensionNoNew_of_data h'' F.spacetime F.lines
  set i : M → h''.Space := h''.fromM ∘ h.fromM with hi
  have E₁ : IsExtensionNoNew A S₁ h''.str i := G.comp (F.change hV hS₂ hS₁)
  have E₂ : IsExtensionNoNew A S₂ h''.str i := E₁.change hV hS₁ hS₂
  refine ⟨h''.Space, inferInstance, h''.str, i, E₁, E₂, fun Y _ 𝒴 g S hS EY => ?_⟩
  have EY₁ := EY.change hV hS hS₁
  have EY₂ := EY.change hV hS hS₂
  haveI : Nonempty Y := ⟨g x₀⟩
  haveI := E₁.t2
  obtain ⟨V, k, k1, k2, k3, k4, k5⟩ := exists_sidePiece h m₂ hV EY₂
  obtain ⟨V', k', l1, l2, l3, l4, l5⟩ := exists_sidePiece h' m₁ hV EY₁
  have P : IsSidePiece true S₂ (Subtype.val : U₂ → M) 𝒴 g h''.str i V ((h''.fromM ∘ h.fromN) ∘ k) :=
    ⟨(h''.emb₁.comp h.emb₂).comp k1, k2, k3, k4, fun v w hw => by
      show h''.fromM (h.fromN (k v)) = h''.fromM (h.fromM w); rw [k5 v w hw, h.agree]⟩
  have hle : h'.ahead ≤ h''.ahead := by
    have e : h.fromM ∘ (Subtype.val : U₁ → M) ⁻¹' (h.fromM '' S₁) = Subtype.val ⁻¹' S₁ := by rw [preimage_comp, preimage_image_eq _ h.emb₁.injective]
    intro y hy
    show y ∈ range f₁ ∪ (dirC false D₁).Iplus ⊤ (f₁ '' _)
    rw [e]; exact hy
  haveI : Nonempty h'.ahead := let ⟨s, hs⟩ := hne hS₁; ⟨h'.toAhead ⟨s, v1 hs⟩⟩
  have P' : IsSidePiece (!true) S₁ (Subtype.val : U₁ → M) 𝒴 g h''.str i V' ((h''.fromN ∘ Set.inclusion hle) ∘ k') :=
    ⟨(h''.emb₂.comp (isIsometricEmbedding_inclusion B₁ hle)).comp l1, l2, l3, l4, fun v w hw => by
      show h''.fromN (Set.inclusion hle (k' v)) = h''.fromM (h.fromM w); rw [l5 v w hw]; exact (h''.agree w).symm⟩
  obtain ⟨φ, φ1, φ2⟩ := exists_embedding P P' hV hS₂ hS₁ EY₂ EY₁ E₂ E₁ h.subset (fun _ hm => h.mem_of_reached hm) h'.subset fun _ hm => h'.mem_of_reached hm
  refine ⟨φ, ⟨E₁.spacetime, E₁.countable, E₁.lines, φ1, ?_, fun z hz => ?_⟩, φ2, fun φ' h1 h2 => embedding_unique hV hS₂ hS₁ h₁ h₂ EY₁ EY₂ h1 φ1 (h2.trans φ2.symm)⟩
  · rw [← image_comp, φ2]
    exact (E₁.change hV hS₁ hS).cauchy
  · obtain ⟨m, rfl⟩ := E₁.noNew z hz
    exact ⟨g m, congrFun φ2 m⟩

/-- **The second paragraph of the remark** (l.2773–2779): « the uniqueness of the maximal globally hyperbolic extension holds in the case of interactions, if one stipulates than no new
interactions can be introduced ». In the hypotheses of `exists_greatest`, `(M, S)`, `S` any Cauchy surface of `M`, has an extension with no new interaction that is maximal, and every other one is
isometric to it by one isometry that is the identity on `M`. -/
theorem exists_unique_maximal [Nonempty M] [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (hV : HasClause A)
    (hS₁ : IsCauchySurfaceV A S₁) (hS₂ : IsCauchySurfaceV A S₂) (h₁ : ∀ x, A.IsInteraction x → x ∉ reached false A S₁)
    (h₂ : ∀ x, A.IsInteraction x → x ∉ reached true A S₂) {S : Set M} (hS : IsCauchySurfaceV A S) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (𝒳 : SingularKStructure (-1) X) (i : M → X), IsExtensionNoNew A S 𝒳 i ∧ IsMaximalNoNew 𝒳 (i '' S) ∧
      (∀ (Y : Type u) (_ : TopologicalSpace Y) (𝒴 : SingularKStructure (-1) Y) (g : M → Y), IsExtensionNoNew A S 𝒴 g →
        ∃ φ : Y → X, IsExtensionNoNew 𝒴 (g '' S) 𝒳 φ ∧ φ ∘ g = i ∧ ∀ φ' : Y → X, 𝒴.IsIsometricEmbedding 𝒳 φ' → φ' ∘ g = i → φ' = φ) ∧
      ∀ (X' : Type u) (_ : TopologicalSpace X') (𝒳' : SingularKStructure (-1) X') (i' : M → X'), IsExtensionNoNew A S 𝒳' i' → IsMaximalNoNew 𝒳' (i' '' S) →
        ∃ ψ : X' ≃ₜ X, 𝒳'.IsIso 𝒳 ψ.toOpenPartialHomeomorph ∧ ψ ∘ i' = i ∧ ψ '' (i' '' S) = i '' S ∧
          ∀ ψ' : X' ≃ₜ X, 𝒳'.IsIso 𝒳 ψ'.toOpenPartialHomeomorph → ψ' ∘ i' = i → ψ' = ψ := by
  obtain ⟨X, _, 𝒳, i, E₁, E₂, hgr⟩ := exists_greatest hM hP hV hS₁ hS₂ h₁ h₂
  haveI := hM.1.t2Space
  have E := E₁.change hV hS₁ hS
  refine ⟨X, _, 𝒳, i, E, fun Y _ 𝒴 k Ek => ?_, fun Y _ 𝒴 g EY => hgr Y _ 𝒴 g S hS EY, fun X' _ 𝒳' i' E' hmax => ?_⟩
  · obtain ⟨φ, φ1, φ2, -⟩ := hgr Y _ 𝒴 (k ∘ i) S hS (Ek.comp E)
    obtain ⟨χ, -, -, hχ⟩ := hgr X _ 𝒳 i S hS E
    have e : φ ∘ k = id := (hχ _ (φ1.emb.comp Ek.emb) (by rw [Function.comp_assoc]; exact φ2)).trans (hχ _ (IsIsometricEmbedding.id 𝒳) rfl).symm
    exact fun y => ⟨φ y, φ1.emb.injective (congrFun e (φ y))⟩
  · obtain ⟨φ, φ1, φ2, hφ⟩ := hgr X' _ 𝒳' i' S hS E'
    obtain ⟨ψ, h1, h2⟩ := φ1.emb.surjective_iff.1 (hmax X _ 𝒳 φ φ1)
    refine ⟨ψ, h2, by rw [h1]; exact φ2, by rw [← image_comp, h1, φ2], fun ψ' h3 h4 => Homeomorph.ext fun x => ?_⟩
    exact congrFun ((hφ ψ' ⟨ψ'.toOpenPartialHomeomorph, by simp, rfl, h3⟩ h4).trans h1.symm) x

/-- With particles only, « maximal » of record (l.2650–2652) is « maximal » among the extensions with no new interaction. -/
theorem isMaximalNoNew_of_particles {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] {𝒳 : SingularKStructure (-1) X} {C : Causal.Causality X} {T : Set X}
    (hX : 𝒳.IsParticleStructure) (hT : 𝒳.IsCauchySurfaceFor C T) (hm : 𝒳.IsMaximalCauchy C T) : IsMaximalNoNew 𝒳 T := by
  intro Y _ 𝒴 k E
  have hno : ∀ y, ¬ 𝒴.IsInteraction y := fun y hy => by
    obtain ⟨x, rfl⟩ := E.noNew y hy
    exact hX.not_isInteraction x ((isInteraction_iff_of_embedding E.emb x).2 hy)
  have hY : 𝒴.IsParticleStructure := fun y hy => E.lines y hy (hno y)
  exact hm Y 𝒴 (𝒴.adsParticleCausality hY) k ⟨E.spacetime, hY⟩ ⟨E.emb, hT, (isCauchySurfaceV_iff (by norm_num) hno (𝒴.adsParticleCausality_toPrecausality hY)).1 E.cauchy⟩

/-- **Two maximal extensions, each for its own interactions** (towards l.2766–2771): if `M` has an interaction, the part `U` of `M` after it, a spacetime of particles with
the Cauchy surface `S₂`, has two extensions, `N` without interaction and `X` with those of `M`, each maximal among the extensions with no other interaction than its own; they are not
isometric. That no spacetime contains both over `U` is not said, and may fail (SCOPE (d)). -/
theorem exists_two_maximal [Nonempty M] [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (hV : HasClause A)
    (hS₁ : IsCauchySurfaceV A S₁) (hS₂ : IsCauchySurfaceV A S₂) (h₁ : ∀ x, A.IsInteraction x → x ∉ reached false A S₁)
    (h₂ : ∀ x, A.IsInteraction x → x ∉ reached true A S₂) {p₀ : M} (hp₀ : A.IsInteraction p₀) :
    ∃ U : Opens M, S₂ ⊆ U ∧ (A.restrictOpens U).IsParticleStructure ∧ IsCauchySurfaceV (A.restrictOpens U) (Subtype.val ⁻¹' S₂) ∧
      ∃ (N X : Type u) (_ : TopologicalSpace N) (_ : TopologicalSpace X) (𝒩 : SingularKStructure (-1) N) (𝒳 : SingularKStructure (-1) X) (f : U → N) (i : U → X),
        (IsSingularAdSSpacetime N 𝒩 ∧ 𝒩.IsParticleStructure ∧ (A.restrictOpens U).IsIsometricEmbedding 𝒩 f ∧ IsCauchySurfaceV 𝒩 (f '' (Subtype.val ⁻¹' S₂)) ∧
          IsMaximalNoNew 𝒩 (f '' (Subtype.val ⁻¹' S₂))) ∧
        (IsSingularAdSSpacetime X 𝒳 ∧ HasParticleLines 𝒳 ∧ (A.restrictOpens U).IsIsometricEmbedding 𝒳 i ∧ IsCauchySurfaceV 𝒳 (i '' (Subtype.val ⁻¹' S₂)) ∧
          IsMaximalNoNew 𝒳 (i '' (Subtype.val ⁻¹' S₂)) ∧ ∃ x, 𝒳.IsInteraction x) ∧
        ¬ ∃ φ : X ≃ₜ N, 𝒳.IsIso 𝒩 φ.toOpenPartialHomeomorph := by
  haveI := hM.1.t2Space
  have hI := hP.hasIsolatedInteractions hM
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hne : S₂.Nonempty := by rcases before_or_after hV hS₂ x₀ with ⟨s, hs, -⟩ | ⟨s, hs, -⟩ <;> exact ⟨s, hs⟩
  haveI : Nonempty M := ⟨x₀⟩
  obtain ⟨U, u1, u2, u3⟩ := exists_part hP hV hS₂ hM.1 hI true h₂
  have hU := hP.restrictOpens u2
  haveI : Nonempty U := let ⟨s, hs⟩ := hne; ⟨⟨s, u1 hs⟩⟩
  have hval := A.isIsometricEmbedding_restrictOpens U
  have hr : range (Subtype.val : U → M) = U := Subtype.range_coe
  have hSU := isCauchySurfaceV_part hV hS₂ hval (hr.symm ▸ u1) true (by rw [hr]; exact u3)
  have hC := (A.restrictOpens U).adsParticleCausality_toPrecausality hU
  obtain ⟨N, _, _, _, 𝒩, D, f, n1, n2, n3⟩ := exists_maximal hU ((isCauchySurfaceV_iff (by norm_num) hU.not_isInteraction hC).1 hSU)
  obtain ⟨X, _, 𝒳, i, E, hm, -⟩ := exists_unique_maximal hM hP hV hS₁ hS₂ h₁ h₂ hS₂
  have e : (i ∘ Subtype.val) '' (Subtype.val ⁻¹' S₂ : Set U) = i '' S₂ := by
    rw [image_comp, image_preimage_eq_inter_range, hr, inter_eq_left.2 u1]
  have hip := (isInteraction_iff_of_embedding E.emb p₀).1 hp₀
  refine ⟨U, u1, hU, hSU, N, X, _, _, 𝒩, 𝒳, f, i ∘ Subtype.val, ⟨n1.isSingularAdSSpacetime, n1, n2.1, (isCauchySurfaceV_iff (by norm_num) n1.not_isInteraction n2.2.2.1).2 n2.2.2,
    isMaximalNoNew_of_particles n1 n2.2.2 n3⟩, ⟨E.spacetime, E.lines, E.emb.comp hval, by rw [e]; exact E.cauchy, by rw [e]; exact hm, _, hip⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  exact n1.not_isInteraction _ ((isInteraction_iff_of_embedding (⟨φ.toOpenPartialHomeomorph, by simp, rfl, hφ⟩ : 𝒳.IsIsometricEmbedding 𝒩 φ) _).1 hip)

end Main

/-! ## 6. A causal curve that comes from an interaction -/

section Start

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **An interaction is a starting point**: `GX.CollisionCauchy.isCurve_of_tendsto_interaction` at the other end. -/
theorem isCurve_of_tendsto_start {p₀ : M} (hp₀ : A.IsInteraction p₀) {g : ℝ → M} (h0 : g 0 = p₀) (hlim : Tendsto g (𝓝[>] 0) (𝓝 p₀))
    (h : ∀ a ∈ Ioo (0 : ℝ) 1, A.IsCurve (KLe κ) fun r => g (a + (1 - a) * r)) : A.IsCurve (KLe κ) g := by
  have hw : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1, a < s ∧ (s - a) / (1 - a) ∈ Icc (0 : ℝ) 1 ∧ g s = (fun r => g (a + (1 - a) * r)) ((s - a) / (1 - a)) ∧
      ∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', (u - a) / (1 - a) ∈ parWin ((s - a) / (1 - a)) ε ∧ g u = (fun r => g (a + (1 - a) * r)) ((u - a) / (1 - a)) := fun s hs => by
    refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    have ha : s / 2 < s := by linarith [hs.1]
    have ha1 : 0 < 1 - s / 2 := by linarith [hs.2]
    generalize s / 2 = a at ha ha1
    have e : ∀ u, g u = (fun r => g (a + (1 - a) * r)) ((u - a) / (1 - a)) := fun u => by
      show g u = g (a + (1 - a) * ((u - a) / (1 - a)))
      rw [mul_div_cancel₀ _ ha1.ne']; congr 1; ring
    refine ⟨ha, ⟨div_nonneg (by linarith) ha1.le, (div_le_one ha1).2 (by linarith [hs.2])⟩, e s, fun ε hε => ⟨min ((1 - a) * ε) (s - a), lt_min (mul_pos ha1 hε) (by linarith), fun u hu => ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, e u⟩⟩⟩
    · have := hu.1.1; have := min_le_left ((1 - a) * ε) (s - a)
      rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ ha1]; linarith
    · have := hu.1.2; have := min_le_left ((1 - a) * ε) (s - a)
      rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ ha1]; linarith
    · exact div_nonneg (by have := hu.1.1; have := min_le_right ((1 - a) * ε) (s - a); linarith) ha1.le
    · exact (div_le_one ha1).2 (by linarith [hu.2.2])
  rw [isCurve_iff]
  have hp₀' := isInteraction_iff.1 hp₀
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ p₀ → s ∈ Ioc (0 : ℝ) 1 := fun s hs h => ⟨lt_of_le_of_ne hs.1 fun e => h (e ▸ h0), hs.2⟩
  refine ⟨fun s hs => ?_, fun s hs hr => ?_, fun s hs hl => ?_⟩
  · rcases hs.1.eq_or_lt with e | e
    · subst e
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, h0]
      refine hlim.mono_left (nhdsWithin_mono _ fun u hu => lt_of_le_of_ne hu.1.1 (Ne.symm hu.2))
    · obtain ⟨a, ha, hsa, h2, h3, h4⟩ := hw s ⟨e, hs.2⟩
      have ha1 : 0 < 1 - a := by linarith [ha.2]
      have h5 := (h a ha).1 _ h2
      have h6 : ContinuousWithinAt ((fun r => g (a + (1 - a) * r)) ∘ fun u => (u - a) / (1 - a)) (Icc 0 1 ∩ Ioi a) s :=
        ContinuousWithinAt.comp (t := Icc 0 1) h5 (by fun_prop) fun u hu => ⟨div_nonneg (by linarith [show a < u from hu.2]) ha1.le, (div_le_one ha1).2 (by linarith [hu.1.2])⟩
      have h7 : ContinuousWithinAt g (Icc 0 1 ∩ Ioi a) s := h6.congr (fun u _ => by
        show g u = g (a + (1 - a) * ((u - a) / (1 - a)))
        rw [mul_div_cancel₀ _ ha1.ne']; congr 1; ring) h3
      exact (continuousWithinAt_inter (Ioi_mem_nhds hsa)).1 h7
  · obtain ⟨a, ha, hsa, h2, h3, h4⟩ := hw s (hlt s hs fun e => hr (e ▸ hp₀'.1))
    exact regClause_transfer h4 (fun u v huv => div_lt_div_of_pos_right (by linarith) (by linarith [ha.2])) ((h a ha).2.1 _ h2 (h3 ▸ hr))
  · obtain ⟨a, ha, hsa, h2, h3, h4⟩ := hw s (hlt s hs fun e => hp₀'.2 (e ▸ hl))
    exact lineClauseS_transfer h4 (fun u v huv => div_lt_div_of_pos_right (by linarith) (by linarith [ha.2])) ((h a ha).2.2 _ h2 (h3 ▸ hl))

/-- **A causal curve that tends to an interaction `p₀` in the past is after `p₀`**, in every open set in which it stays. -/
theorem le_of_tendsto_start (hκ : κ ≤ 0) {p₀ : M} (hp₀ : A.IsInteraction p₀) {I : Set ℝ} {c : ℝ → M} (hc : (leCausality A).CausalCurveIn ⊤ I c)
    (hno : ∀ b, ¬ IsLeast I b) (hlim : ∀ N : Opens M, p₀ ∈ N → ∃ s₀ ∈ I, ∀ s ∈ I, s ≤ s₀ → c s ∈ N) (N : Opens M) (hN : p₀ ∈ N) :
    ∃ s₀ ∈ I, ∀ s ∈ I, s ≤ s₀ → (leCausality A).le N p₀ (c s) := by
  obtain ⟨s₀, hs₀, h0⟩ := hlim N hN
  refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
  have hπ := Real.pi_pos
  set I' := Real.arctan '' I with hI'
  have hbdd : BddBelow I' := ⟨-(Real.pi / 2), by rintro _ ⟨t, -, rfl⟩; exact (Real.neg_pi_div_two_lt_arctan t).le⟩
  set b := sInf I' with hb
  have hlow : ∀ s ∈ I, b < Real.arctan s := fun s hs => by
    obtain ⟨t, ht, hst⟩ : ∃ t ∈ I, t < s := by
      by_contra hn
      push Not at hn
      exact hno s ⟨hs, fun t ht => hn t ht⟩
    exact (csInf_le hbdd (mem_image_of_mem _ ht)).trans_lt (Real.arctan_strictMono hst)
  have hsb := hlow s hs
  have hbπ : -(Real.pi / 2) ≤ b := le_csInf ⟨_, mem_image_of_mem _ hs⟩ (by rintro _ ⟨t, -, rfl⟩; exact (Real.neg_pi_div_two_lt_arctan t).le)
  have hsπ := Real.arctan_lt_pi_div_two s
  set a := Real.arctan s with ha
  set ψ : ℝ → ℝ := fun u => Real.tan (b + (a - b) * u) with hψ
  have hba : 0 < a - b := sub_pos.2 hsb
  have hin : ∀ u ∈ Ioc (0 : ℝ) 1, b + (a - b) * u ∈ Ioc b a := fun u hu => ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hin' : ∀ u ∈ Ioc (0 : ℝ) 1, b + (a - b) * u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun u hu => ⟨hbπ.trans_lt (hin u hu).1, (hin u hu).2.trans_lt hsπ⟩
  have hψa : ∀ u ∈ Ioc (0 : ℝ) 1, Real.arctan (ψ u) = b + (a - b) * u := fun u hu => Real.arctan_tan (hin' u hu).1 (hin' u hu).2
  have hψI : ∀ u ∈ Ioc (0 : ℝ) 1, ψ u ∈ I ∧ ψ u ≤ s := fun u hu => by
    have h1 : ψ u ≤ s := Real.arctan_strictMono.le_iff_le.1 (by rw [hψa u hu]; exact (hin u hu).2)
    obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := exists_lt_of_csInf_lt (⟨_, mem_image_of_mem _ hs⟩ : I'.Nonempty) (hin u hu).1
    rw [← hψa u hu] at h2
    exact ⟨hc.ordConnected.out ht hs ⟨(Real.arctan_strictMono.lt_iff_lt.1 h2).le, h1⟩, h1⟩
  have hψm : StrictMonoOn ψ (Ioc 0 1) := fun u hu v hv huv => Real.arctan_strictMono.lt_iff_lt.1 (by rw [hψa u hu, hψa v hv]; nlinarith)
  have hψc : ContinuousOn ψ (Ioc 0 1) := Real.continuousOn_tan_Ioo.comp (by fun_prop) hin'
  have h2 : (leCausality A).CausalCurveIn ⊤ (Ioc 0 1) (c ∘ ψ) := hc.comp ⟨1, one_pos, le_rfl⟩ ordConnected_Ioc hψm hψc fun u hu => (hψI u hu).1
  have h3 := (causalCurveIn_iff hκ).1 h2
  classical
  set g : ℝ → M := fun u => if 0 < u then c (ψ u) else p₀ with hg
  have hg1 : ∀ u, 0 < u → g u = c (ψ u) := fun u hu => if_pos hu
  have hg2 : g 0 = p₀ := if_neg (lt_irrefl _)
  have hcurve : A.IsCurve (KLe κ) g := by
    refine isCurve_of_tendsto_start hp₀ hg2 ?_ fun b' hb' => ?_
    · intro W hW
      obtain ⟨W', hW', hWo, hpW⟩ := mem_nhds_iff.1 hW
      obtain ⟨t, ht, h4⟩ := hlim ⟨W', hWo⟩ hpW
      have h5 : ∃ u₀ ∈ Ioc (0 : ℝ) 1, ψ u₀ ≤ t := by
        have h6 := hlow t ht
        have h7 : min 1 ((Real.arctan t - b) / (a - b)) ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (div_pos (by linarith) hba), min_le_left _ _⟩
        refine ⟨_, h7, Real.arctan_strictMono.le_iff_le.1 ?_⟩
        rw [hψa _ h7]
        have h8 := min_le_right 1 ((Real.arctan t - b) / (a - b))
        rw [le_div_iff₀ hba] at h8
        linarith
      obtain ⟨u₀, hu₀, h6⟩ := h5
      show ∀ᶠ u in 𝓝[>] 0, g u ∈ W
      filter_upwards [Ioc_mem_nhdsGT hu₀.1] with u hu
      rw [hg1 u hu.1]
      have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hu₀.2⟩
      exact hW' (h4 _ (hψI u hu').1 ((hψm.monotoneOn hu' hu₀ hu.2).trans h6))
    · refine isCurve_congr (h3.2.2 b' ⟨hb'.1, hb'.2.le⟩ 1 ⟨one_pos, le_rfl⟩ hb'.2) fun r hr => ?_
      exact hg1 _ (by nlinarith [hr.1, hr.2, hb'.1, hb'.2])
  have hψ1 : ψ 1 = s := by
    show Real.tan (b + (a - b) * 1) = s
    rw [mul_one, add_sub_cancel]; exact Real.tan_arctan s
  refine (le_iff hκ).2 ⟨g, hcurve, fun u hu => ?_, hg2, by rw [hg1 1 one_pos, hψ1]⟩
  rcases hu.1.eq_or_lt with e | e
  · rw [← e, hg2]; exact hN
  · rw [hg1 u e]
    obtain ⟨k1, k2⟩ := hψI u ⟨e, hu.2⟩
    exact h0 _ k1 (k2.trans hss)

end Start

/-! ## 7. Cauchy surfaces from a time function, in a part with particles only -/

section Levels

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {G : Opens M}

/-- No time-like curve of a causal spacetime of particles is closed. -/
theorem irrefl_of_particles {C : Causal.Causality M} (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hcaus : C.IsCausal) (x : M) : ¬ C.lt ⊤ x x := by
  intro h
  obtain ⟨z, ⟨γ, hγ, -, h0, h1⟩, hz⟩ := Relation.TransGen.head'_iff.1 ((lt_iff_of_toPrecausality hC ⊤ x x).1 h)
  have hzx := le_of_reflTransGen hC (hz.mono fun _ _ h => h.mono_curves fun _ hc => hc.mono fun _ _ h => KLt.kle h)
  have hc := (InextensibleCurves.causalCurveIn_iff (by norm_num) hC).2 (InextensibleCurves.isCausalCurveOver_Icc_iff.2 (hγ.mono fun _ _ h => KLt.kle h))
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, x = γ s := fun s hs =>
    hcaus (h0 ▸ hc.le_of_le ⟨le_rfl, zero_le_one⟩ hs hs.1) (C.le_trans (h1 ▸ hc.le_of_le hs ⟨zero_le_one, le_rfl⟩ hs.2) hzx)
  exact hA.not_isInteraction x (CauchyPrinted.isCurve_klt_const_iff.1 (isCurve_congr hγ hconst))

theorem le_val (hG : (A.restrictOpens G).IsParticleStructure) {x y : G} (h : ((A.restrictOpens G).adsParticleCausality hG).le ⊤ x y) : (leCausality A).le ⊤ (x : M) y := by
  have hC := (A.restrictOpens G).adsParticleCausality_toPrecausality hG
  obtain ⟨c, hc, h0, h1⟩ := ((hG.localInputs hC).arc ⊤ le_rfl x y).1.1 h
  have h2 := InextensibleCurves.isCausalCurveOver_Icc_iff.1 ((InextensibleCurves.causalCurveIn_iff (by norm_num) hC).1 (hc.causalCurveIn_Icc zero_le_one))
  exact (le_iff (by norm_num)).2 ⟨_, (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 h2, fun _ _ => trivial, congrArg Subtype.val h0, congrArg Subtype.val h1⟩

variable [T2Space M] {σ : M → ℝ}

/-- **A causal curve that stays, before a time or after one, in a compact set of a part with particles only is extensible in it.** -/
theorem extensible_part (hG : (A.restrictOpens G).IsParticleStructure) (hσ : Continuous σ) (hs : ∀ x y, (leCausality A).le ⊤ x y → x ≠ y → σ x < σ y) {I : Set ℝ} {c : ℝ → G}
    (hc : ((A.restrictOpens G).adsParticleCausality hG).CausalCurveIn ⊤ I c) {K : Set G} (hK : IsCompact K) {s₁ : ℝ} (hs₁ : s₁ ∈ I)
    (hmem : (∀ s ∈ I, s ≤ s₁ → c s ∈ K) ∨ ∀ s ∈ I, s₁ ≤ s → c s ∈ K) : ((A.restrictOpens G).adsParticleCausality hG).Extensible ⊤ I c := by
  have hC := (A.restrictOpens G).adsParticleCausality_toPrecausality hG
  have L := hG.localInputs hC
  set C := (A.restrictOpens G).adsParticleCausality hG with hCdef
  have hst : ∀ x y : G, C.le ⊤ x y → x ≠ y → σ x < σ y := fun x y h hne => hs _ _ (le_val hG h) fun e => hne (Subtype.ext e)
  have hcaus : C.IsCausal := fun x y h1 h2 => by
    by_contra hne
    exact absurd (hst x y h1 hne) (not_lt.2 (hst y x h2 (Ne.symm hne)).le)
  rcases hmem with h | h
  · refine Causal.Causality.Extensible.of_dual_reverse (extensible_of_compact (C := C.dual) L.dual.arc (Causal.Causality.dual_isCausal.2 hcaus) L.dual.static (f := fun x => -σ x)
      (by fun_prop) (fun x y h1 hne => neg_lt_neg (hst y x h1 (Ne.symm hne))) hK hc.reverse (s₁ := -s₁) (by simpa using hs₁) fun s hs' hss => h (-s) hs' (by linarith))
  · exact extensible_of_compact L.arc hcaus L.static (f := fun x => σ x) (by fun_prop) hst hK hc hs₁ h

/-- The same for a curve of `M` that meets no interaction, extended in `M`. -/
theorem extensible_off (hL : HasParticleLines A) (hσ : Continuous σ) (hs : ∀ x y, (leCausality A).le ⊤ x y → x ≠ y → σ x < σ y) {I : Set ℝ} {c : ℝ → M}
    (hc : (leCausality A).CausalCurveIn ⊤ I c) (hoff : ∀ s ∈ I, c s ∈ off A) {K : Set M} (hK : IsCompact K) (hKo : K ⊆ off A) {s₁ : ℝ} (hs₁ : s₁ ∈ I)
    (hmem : (∀ s ∈ I, s ≤ s₁ → c s ∈ K) ∨ ∀ s ∈ I, s₁ ≤ s → c s ∈ K) : (leCausality A).Extensible ⊤ I c := by
  classical
  let d : ℝ → off A := fun s => if hs : s ∈ I then ⟨c s, hoff s hs⟩ else ⟨c s₁, hoff s₁ hs₁⟩
  have hd : ∀ s ∈ I, (d s : M) = c s := fun s hs => by simp only [d, dif_pos hs]
  have hCY := (A.restrictOpens (off A)).adsParticleCausality_toPrecausality hL.off
  have hdc : InextensibleCurves.IsCausalCurveOver (A.restrictOpens (off A)) I d := by
    refine ⟨hc.nonempty, hc.ordConnected, fun a ha b hb hab => (isCurve_restrictOpens_iff (isKInvariant_kle _)).2 ?_⟩
    exact isCurve_congr (((causalCurveIn_iff (by norm_num)).1 hc).2.2 a ha b hb hab) fun u hu => hd _ (hc.ordConnected.out ha hb ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)
  have hK' : IsCompact (Subtype.val ⁻¹' K : Set (off A)) := (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKo)).2 hK
  obtain ⟨I', c', h1⟩ := extensible_part hL.off hσ hs ((InextensibleCurves.causalCurveIn_iff (by norm_num) hCY).2 hdc) hK' hs₁
    (hmem.imp (fun h s hs hss => by show (d s : M) ∈ K; rw [hd s hs]; exact h s hs hss) fun h s hs hss => by show (d s : M) ∈ K; rw [hd s hs]; exact h s hs hss)
  haveI : Nonempty (off A) := ⟨d s₁⟩
  obtain ⟨ψ, f1, f2, f3⟩ := A.isIsometricEmbedding_restrictOpens (off A)
  refine (extensible_of_isIso (by norm_num) f3 f1 ⟨I', c', (InextensibleCurves.strictlyExtends_iff (by norm_num) hCY).1 h1⟩).of_comp (ψ := id) strictMonoOn_id (mapsTo_id _) (surjOn_id _) fun s hs => ?_
  show ψ (d s) = c s
  rw [f2]; exact hd s hs

/-- **A level of a time function is a Cauchy surface**, if a causal curve on which the function has one sign stays, at an end, in a compact set; and there is one of record, space-like and `C¹` off the lines, in every neighbourhood of it. -/
theorem exists_cauchy_level [SecondCountableTopology M] (hG : (A.restrictOpens G).IsParticleStructure) (hσ : Continuous σ) (hs : ∀ x y, (leCausality A).le ⊤ x y → x ≠ y → σ x < σ y)
    (hneg : ∀ I (c : ℝ → G), ((A.restrictOpens G).adsParticleCausality hG).CausalCurveIn ⊤ I c → (∀ s ∈ I, 0 ≤ σ (c s)) → ∃ s₁ ∈ I, ∃ K : Set G, IsCompact K ∧ ∀ s ∈ I, s ≤ s₁ → c s ∈ K)
    (hpos : ∀ I (c : ℝ → G), ((A.restrictOpens G).adsParticleCausality hG).CausalCurveIn ⊤ I c → (∀ s ∈ I, σ (c s) ≤ 0) → ∃ s₁ ∈ I, ∃ K : Set G, IsCompact K ∧ ∀ s ∈ I, s₁ ≤ s → c s ∈ K)
    {O : Set G} (hO : IsOpen O) (hSO : ∀ x : G, σ x = 0 → x ∈ O) : ∃ S : Set G, IsCauchySurfaceV (A.restrictOpens G) S ∧ S ⊆ O := by
  have hC := (A.restrictOpens G).adsParticleCausality_toPrecausality hG
  set C := (A.restrictOpens G).adsParticleCausality hG with hCdef
  have hst : ∀ x y : G, C.le ⊤ x y → x ≠ y → σ x < σ y := fun x y h hne => hs _ _ (le_val hG h) fun e => hne (Subtype.ext e)
  have hcaus : C.IsCausal := fun x y h1 h2 => by
    by_contra hne
    exact absurd (hst x y h1 hne) (not_lt.2 (hst y x h2 (Ne.symm hne)).le)
  have hle : ∀ x y : G, C.le ⊤ x y → σ x ≤ σ y := fun x y h => by
    by_cases e : x = y
    · rw [e]
    · exact (hst x y h e).le
  have hach : C.IsAchronal {x : G | σ x = 0} := fun x hx y hy h => by
    by_cases e : x = y
    · subst e; exact irrefl_of_particles hG hC hcaus x h
    · have := hst x y (C.le_of_lt h) e
      rw [show σ x = 0 from hx, show σ y = 0 from hy] at this
      exact lt_irrefl _ this
  have hS : C.IsCauchySurface {x : G | σ x = 0} := fun I c hc => by
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ I, σ (c a) < 0 := by
      by_contra hn
      push Not at hn
      obtain ⟨s₁, hs₁, K, hK, h⟩ := hneg I c hc.1 hn
      exact hc.2 (extensible_part hG hσ hs hc.1 hK hs₁ (Or.inl h))
    obtain ⟨b, hb, hb'⟩ : ∃ b ∈ I, 0 < σ (c b) := by
      by_contra hn
      push Not at hn
      obtain ⟨s₁, hs₁, K, hK, h⟩ := hpos I c hc.1 hn
      exact hc.2 (extensible_part hG hσ hs hc.1 hK hs₁ (Or.inr h))
    have hab : a ≤ b := le_of_not_ge fun h => absurd (hle _ _ (hc.1.le_of_le hb ha h)) (not_le.2 (ha'.trans hb'))
    have hcont : ContinuousOn (fun t => σ (c t)) (Icc a b) := (hσ.comp continuous_subtype_val).comp_continuousOn (Causal.CurveOn.continuousOn C.isRelFamily_le (hc.1.curve a ha b hb))
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc hab hcont ⟨ha'.le, hb'.le⟩
    refine ⟨c t, ⟨mem_image_of_mem c (hc.1.ordConnected.out ha hb ht), h0⟩, ?_⟩
    rintro _ ⟨⟨u, hu, rfl⟩, hu0⟩
    have hu0 : σ (c u) = 0 := hu0
    have h0 : σ (c t) = 0 := h0
    by_contra hne
    rcases le_total u t with h | h
    · linarith [hst _ _ (hc.1.le_of_le hu (hc.1.ordConnected.out ha hb ht) h) hne]
    · linarith [hst _ _ (hc.1.le_of_le (hc.1.ordConnected.out ha hb ht) hu h) (Ne.symm hne)]
  obtain ⟨H, h1, h2, -⟩ := GX.CauchySmoothing.exists_isSmoothCauchySurfaceFor hG hC hach hS hO hSO
  exact ⟨_, (isCauchySurfaceV_iff (by norm_num) hG.not_isInteraction hC).2 h1.1, h2⟩

/-- **A Cauchy surface of a past set (a future set) that every inextendible curve enters is one of the whole**, if it is closed there. -/
theorem isCauchySurfaceV_of_part (b : Bool) (hG : (A.restrictOpens G).IsParticleStructure) {S : Set G} (hS : IsCauchySurfaceV (A.restrictOpens G) S)
    (hcl : IsClosed (Subtype.val '' S : Set M)) (hstay : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 1 ∈ G → γ 0 ∈ G)
    (hmeet : ∀ I c, IsInextendibleFor (A.IsCurveV (KLe (-1))) I c → ∃ s ∈ I, c s ∈ G) [Nonempty G] : IsCauchySurfaceV A (Subtype.val '' S : Set M) := by
  have hval := A.isIsometricEmbedding_restrictOpens G
  have hr : range (Subtype.val : G → M) = G := Subtype.range_coe
  have hnoG : ∀ x ∈ G, ¬ A.IsInteraction x := fun x hx hi => hG.not_isInteraction ⟨x, hx⟩ ((isInteraction_iff_of_embedding hval _).2 hi)
  have hmem : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → γ 1 ∈ G → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ G := fun γ hγ h1 s hs => by
    rcases hs.2.eq_or_lt with e | e
    · rw [e]; exact h1
    have h2 := (curveOver_dir b hγ).2.2 s hs 1 ⟨zero_le_one, le_rfl⟩ e
    have := hstay _ h2 (by simpa using h1)
    simpa using this
  obtain ⟨g, hg, hg'⟩ := exists_inverse hval
  refine ⟨?_, ?_, (meets_dir b).2 fun I c hc => ?_⟩
  · obtain ⟨ψ, h1, h2, h3⟩ := hval
    rw [← h2] at hcl ⊢
    exact h3.isSpacelikeSurface_image (fun x _ => h1 ▸ mem_univ x) hS.1 hcl
  · have key : IsAchronalFor (dir b (A.IsCurveV (KLe (-1)))) univ (Subtype.val '' S : Set M) := by
      rintro γ hγ - ⟨x, hx, h0⟩ ⟨y, hy, h1⟩ ⟨s, hs, hne⟩
      have hm := hmem γ hγ (h1 ▸ y.2)
      have h2 := hg' b γ hγ (by rw [hr]; exact hm)
      have e0 : g (γ 0) = x := by rw [← h0]; exact hg x
      have e1 : g (γ 1) = y := by rw [← h1]; exact hg y
      refine IsExtensionData.isAchronalFor_dir b hS.2.1 _ h2 (fun _ _ => trivial) (by show g (γ 0) ∈ S; rw [e0]; exact hx) (by show g (γ 1) ∈ S; rw [e1]; exact hy) ⟨s, hs, fun e => hne ?_⟩
      have e' : g (γ s) = g (γ 0) := e
      have k : ((g (γ s) : G) : M) = γ s := by have := hg ⟨γ s, hm s hs⟩; exact congrArg Subtype.val this
      rw [← k, e', e0, h0]
    have := IsExtensionData.isAchronalFor_dir b key
    cases b
    · rwa [show dir false (dir false (A.IsCurveV (KLe (-1)))) = A.IsCurveV (KLe (-1)) from rev_rev (A.IsCurveV (KLe (-1)))] at this
    · exact this
  · have hne : {t ∈ I | c t ∈ (G : Set M)}.Nonempty := by
      cases b
      · obtain ⟨s, hs, h⟩ := hmeet _ _ (by have := inextendible_neg hc; rwa [show rev (dir false (A.IsCurveV (KLe (-1)))) = A.IsCurveV (KLe (-1)) from rev_rev (A.IsCurveV (KLe (-1)))] at this)
        exact ⟨-s, hs, h⟩
      · obtain ⟨s, hs, h⟩ := hmeet _ _ hc; exact ⟨s, hs, h⟩
    have hcont : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → ContinuousOn γ (Icc 0 1) := fun _ => dir_continuousOn b
    have hfut : ∀ γ, dir b (A.IsCurveV (KLe (-1))) γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (univ : Set M)) → γ 1 ∈ (G : Set M) → γ 0 ∈ (G : Set M) := fun γ hγ _ h => hstay γ hγ h
    set I₁ := {t ∈ I | c t ∈ (G : Set M)} with hI₁
    have hsub : ∀ {J : Set ℝ}, J.OrdConnected → ∀ a ∈ J, ∀ b ∈ J, a < b → ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ J := fun hJ a ha b hb hab s hs =>
      hJ.out ha hb ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hgc : ∀ t ∈ I₁, ((g (c t) : G) : M) = c t := fun t ht => by have := hg ⟨c t, ht.2⟩; exact congrArg Subtype.val this
    have ho : I₁.OrdConnected := ⟨fun x hx y hy z hz => ⟨hc.1.2.1.out hx.1 hy.1 hz,
      mem_of_later hcont G.isOpen isOpen_univ (union_univ _) hfut hc.1 (hc.1.2.1.out hx.1 hy.1 hz) hy.1 hz.2 hy.2⟩⟩
    have hc₁ : CurveOver (dir b ((A.restrictOpens G).IsCurveV (KLe (-1)))) I₁ (g ∘ c) := ⟨hne, ho, fun a ha b' hb hab =>
      hg' b _ (hc.1.2.2 a ha.1 b' hb.1 hab) fun s hs => by rw [hr]; exact (hsub ho a ha b' hb hab s hs).2⟩
    have hin : IsInextendibleFor (dir b ((A.restrictOpens G).IsCurveV (KLe (-1)))) I₁ (g ∘ c) := by
      refine ⟨hc₁, ?_⟩
      rintro ⟨I', c', k1, ⟨φ, p1, p2, p3, p4⟩, t', ht', k3⟩
      obtain ⟨t, ht, ht2, e⟩ := inextendible_first hcont (fun _ _ => dir_congr b)
        (fun I c t₀ ht₀ hP ho h₁ h₂ => curveOver_concat (by norm_num) b ht₀ (hnoG _ hP.1) ho h₁ h₂)
        G.isOpen isOpen_univ (union_univ _) hfut hc (curveOver_comp b hval k1) (fun t _ => (c' t).2) p1 p2 p3
        (fun t ht ht2 => by show ((c' (φ t) : G) : M) = c t; rw [p4 t ⟨ht, ht2⟩]; exact hgc t ⟨ht, ht2⟩) ht' hne
      exact k3 t ⟨ht, ht2⟩ (Subtype.ext (e.trans (hgc t ⟨ht, ht2⟩).symm))
    obtain ⟨x, ⟨t, ht, rfl⟩, hx⟩ := (meets_dir b).1 hS.2.2 I₁ _ hin
    exact ⟨c t, ⟨t, ht.1, rfl⟩, _, hx, hgc t ht⟩

end Levels

/-! ## 8. A spacetime with one interaction and Cauchy surfaces before and after it -/

section Cone

open GX.HSTri GX.HSTri.SideTriangle GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice GX.CollisionGlue

variable {T : HSTriangle} {B : LiftedSingularHSStructure Dbl} {θ : ℝ} [Fact (0 < θ)] {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → Causal.Minkowski 2}

/-- Off the closed past cone of the vertex a causal curve of `e(Σ)` moves away from the axis, or towards it, less than the static time grows. -/
theorem speed (h : IsFoldModel T B J V) {γ : ℝ → Susp Dbl} (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h0 : ¬ rd (V (γ a)) ≤ -tm (V (γ a))) : |rd (V (γ b)) - rd (V (γ a))| ≤ tm (V (γ b)) - tm (V (γ a)) := by
  rcases hab.eq_or_lt with e | e
  · rw [e]; simp
  have hs : ∀ s ∈ Icc a b, γ s ∈ J.source := fun s hs => mem_source_of_not_past h (past_cone_notMem h hγ ha hs.1 (hs.2.trans hb) h0)
  have k := dist_le_of_isCurve_sub h.iso hγ ha e hb hs
  have k1 := rad_le_add_dist (J (γ a)).2 (J (γ b)).2
  have k2 := rad_le_add_dist (J (γ b)).2 (J (γ a)).2
  rw [dist_comm] at k2
  obtain ⟨e1, e2⟩ := h.coord _ (hs a (left_mem_Icc.2 hab))
  obtain ⟨e3, e4⟩ := h.coord _ (hs b (right_mem_Icc.2 hab))
  rw [e1, e3] at k; rw [e2, e4] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The end of a causal curve is in the closed past cone, or it is read from the start, or from the point where the curve leaves the cone. -/
theorem exists_exit (h : IsFoldModel T B J V) {γ : ℝ → Susp Dbl} (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) :
    rd (V (γ 1)) ≤ -tm (V (γ 1)) ∨ ∃ c ∈ Icc (0 : ℝ) 1, (c = 0 ∨ rd (V (γ c)) ≤ -tm (V (γ c))) ∧ |rd (V (γ 1)) - rd (V (γ c))| ≤ tm (V (γ 1)) - tm (V (γ c)) := by
  by_cases h1 : rd (V (γ 1)) ≤ -tm (V (γ 1))
  · exact Or.inl h1
  refine Or.inr ?_
  by_cases h0 : rd (V (γ 0)) ≤ -tm (V (γ 0))
  swap
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl rfl, speed h hγ le_rfl zero_le_one le_rfl h0⟩
  have cr : ContinuousOn (fun s => rd (V (γ s))) (Icc 0 1) := (continuous_rd.comp h.cont).comp_continuousOn hγ.1
  have ct : ContinuousOn (fun s => tm (V (γ s))) (Icc 0 1) := (continuous_tm.comp h.cont).comp_continuousOn hγ.1
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ (fun s => rd (V (γ s)) + tm (V (γ s))) ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset ((cr.add ct).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨c, ⟨hc, hc0⟩, hmax⟩ := hK.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, by show _ ≤ (0 : ℝ); linarith⟩
  have hc0 : rd (V (γ c)) + tm (V (γ c)) ≤ 0 := hc0
  have hc1 : c < 1 := lt_of_le_of_ne hc.2 fun e => h1 (by rw [e] at hc0; linarith)
  refine ⟨c, hc, Or.inr (by linarith), ?_⟩
  have hF : ContinuousWithinAt (fun s => |rd (V (γ 1)) - rd (V (γ s))| - (tm (V (γ 1)) - tm (V (γ s)))) (Icc 0 1) c :=
    ((continuousWithinAt_const.sub (cr c hc)).abs).sub (continuousWithinAt_const.sub (ct c hc))
  haveI : (𝓝[>] c).NeBot := inferInstance
  have hle : 𝓝[>] c ≤ 𝓝[Icc 0 1] c := le_inf nhdsWithin_le_nhds (le_principal_iff.2 (by
    filter_upwards [Ioc_mem_nhdsGT hc1] with u hu using ⟨hc.1.trans hu.1.le, hu.2⟩))
  have := le_of_tendsto (b := (0 : ℝ)) (hF.mono_left hle) (by
    filter_upwards [Ioc_mem_nhdsGT hc1] with u hu
    have := speed h hγ (hc.1.trans hu.1.le) hu.2 le_rfl fun h2 => absurd (hmax ⟨⟨hc.1.trans hu.1.le, hu.2⟩, by show _ ≤ (0 : ℝ); linarith⟩) (not_le.2 hu.1)
    linarith)
  linarith

/-- The past rim: `σ − t` off the closed past cone, `−2t` in it. -/
def rim (V : Susp Dbl → Causal.Minkowski 2) (z : Susp Dbl) : ℝ := max (rd (V z) - tm (V z)) (-2 * tm (V z))

/-- **The domain**: `t > −1/2` in the closed past cone of the vertex, `|t| + σ < 1` off it. -/
def dom (h : IsFoldModel T B J V) : Opens (Susp Dbl) :=
  ⟨{z | rim V z < 1 ∧ rd (V z) + tm (V z) < 1}, (isOpen_lt (((continuous_rd.comp h.cont).sub (continuous_tm.comp h.cont)).max (continuous_const.mul (continuous_tm.comp h.cont))) continuous_const).inter
    (isOpen_lt ((continuous_rd.comp h.cont).add (continuous_tm.comp h.cont)) continuous_const)⟩

theorem mem_dom (h : IsFoldModel T B J V) {z : Susp Dbl} (hz : z ∈ dom h) : rd (V z) - tm (V z) < 1 ∧ -2 * tm (V z) < 1 ∧ rd (V z) + tm (V z) < 1 ∧ 0 ≤ rd (V z) :=
  ⟨(max_lt_iff.1 hz.1).1, (max_lt_iff.1 hz.1).2, hz.2, rd_nonneg _⟩

/-- The structure of the domain. -/
def coneStr (h : IsFoldModel T B J V) : SingularKStructure (-1) (dom h) := (B.kSuspStructure (-1)).restrictOpens (dom h)

/-- The time function that vanishes on the surface before the vertex. -/
def before (V : Susp Dbl → Causal.Minkowski 2) (z : Susp Dbl) : ℝ := min (3 * tm (V z) + 1) (2 * tm (V z) + 1 - rd (V z))

/-- The time function that vanishes on the surface after the vertex. -/
def after (V : Susp Dbl → Causal.Minkowski 2) (z : Susp Dbl) : ℝ := max (tm (V z) - 1) (2 * tm (V z) - 1 + rd (V z))

/-- What grows along a causal curve of the domain, from `x` to `y`. -/
theorem step (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) {x y : dom h} (hxy : (leCausality (coneStr h)).le ⊤ x y) (hne : x ≠ y) :
    tm (V x) < tm (V y) ∧ before V x < before V y ∧ after V x < after V y ∧ rim V y ≤ rim V x ∧
      (¬ rd (V x) ≤ -tm (V x) → ¬ rd (V y) ≤ -tm (V y) ∧ |rd (V y) - rd (V x)| ≤ tm (V y) - tm (V x)) ∧ (rd (V x) ≤ tm (V x) → rd (V y) ≤ tm (V y)) := by
  obtain ⟨γ, hγ, -, rfl, rfl⟩ := (le_iff (by norm_num)).1 hxy
  have hγ' : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) (Subtype.val ∘ γ) := (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ
  have hπ := Real.pi_gt_three
  have hC : ∀ s : ℝ, |tm (V ((Subtype.val ∘ γ) s))| < Real.pi / 2 := fun s => by
    obtain ⟨k1, k2, k3, k4⟩ := mem_dom h (γ s).2
    exact abs_lt.2 ⟨by show _ < tm (V (γ s)); linarith, by show tm (V (γ s)) < _; linarith⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht : tm (V (γ 0)) < tm (V (γ 1)) := time_strict (γ := Subtype.val ∘ γ) h hB hB' hγ' le_rfl le_rfl (fun s _ => hC s) ⟨1, i1, fun e => hne (Subtype.ext e).symm⟩
  have hsp : ¬ rd (V (γ 0)) ≤ -tm (V (γ 0)) → ¬ rd (V (γ 1)) ≤ -tm (V (γ 1)) ∧ |rd (V (γ 1)) - rd (V (γ 0))| ≤ tm (V (γ 1)) - tm (V (γ 0)) := fun h0 =>
    ⟨past_cone_notMem (γ := Subtype.val ∘ γ) h hγ' le_rfl zero_le_one le_rfl h0, speed (γ := Subtype.val ∘ γ) h hγ' le_rfl zero_le_one le_rfl h0⟩
  have hr0 := rd_nonneg (V (γ 0))
  have hr1 := rd_nonneg (V (γ 1))
  have hmid : rd (V (γ 1)) ≤ -tm (V (γ 1)) ∨ (¬ rd (V (γ 0)) ≤ -tm (V (γ 0)) ∧ |rd (V (γ 1)) - rd (V (γ 0))| ≤ tm (V (γ 1)) - tm (V (γ 0))) ∨
      ∃ r t : ℝ, rd (V (γ 0)) ≤ -tm (V (γ 0)) ∧ r ≤ -t ∧ tm (V (γ 0)) ≤ t ∧ |rd (V (γ 1)) - r| ≤ tm (V (γ 1)) - t := by
    by_cases h0 : rd (V (γ 0)) ≤ -tm (V (γ 0))
    swap
    · exact Or.inr (Or.inl ⟨h0, (hsp h0).2⟩)
    rcases exists_exit (γ := Subtype.val ∘ γ) h hγ' with h1 | ⟨c, hc, h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr (Or.inr ⟨rd (V (γ c)), tm (V (γ c)), h0, ?_, tm_le (γ := Subtype.val ∘ γ) h hB hB' hγ' le_rfl hc.1 hc.2 fun s _ => hC s, h2⟩)
      rcases h1 with rfl | h1
      · exact h0
      · exact h1
  have hback : rd (V (γ 1)) ≤ -tm (V (γ 1)) → rd (V (γ 0)) ≤ -tm (V (γ 0)) := fun h1 => by
    by_contra h0; exact (hsp h0).1 h1
  refine ⟨ht, ?_, ?_, ?_, hsp, fun h0 => ?_⟩
  · refine lt_min (((min_le_left _ _).trans_lt (by linarith))) ?_
    rcases hmid with h1 | ⟨-, h1⟩ | ⟨r, t, h0, h1, h2, h3⟩
    · exact (min_le_left _ _).trans_lt (by linarith)
    · have := abs_le.1 h1; exact (min_le_right _ _).trans_lt (by linarith [this.2])
    · have := abs_le.1 h3; exact (min_le_left _ _).trans_lt (by linarith [this.2])
  · refine max_lt ((by linarith : tm (V (γ 0)) - 1 < tm (V (γ 1)) - 1).trans_le (le_max_left _ _)) ?_
    by_cases h0 : rd (V (γ 0)) ≤ -tm (V (γ 0))
    · exact lt_of_lt_of_le (by linarith : _ < tm (V (γ 1)) - 1) (le_max_left _ _)
    · have := abs_le.1 (hsp h0).2; exact lt_of_lt_of_le (by linarith [this.1]) (le_max_right _ _)
  · refine max_le ?_ ((by linarith : -2 * tm (V (γ 1)) ≤ -2 * tm (V (γ 0))).trans (le_max_right _ _))
    rcases hmid with h1 | ⟨-, h1⟩ | ⟨r, t, h0, h1, h2, h3⟩
    · exact le_trans (by linarith) (le_max_right _ _)
    · have := abs_le.1 h1; exact le_trans (by linarith [this.2]) (le_max_left _ _)
    · have := abs_le.1 h3; exact le_trans (by linarith [this.2]) (le_max_right _ _)
  · by_cases h1 : rd (V (γ 0)) ≤ -tm (V (γ 0))
    · exact rd_le_tm_of_vertex (γ := Subtype.val ∘ γ) h hB hB' hγ' le_rfl zero_le_one le_rfl (fun s _ => hC s)
        (mem_O_of_tm_rd h (show tm (V (γ 0)) = 0 by linarith) (show rd (V (γ 0)) = 0 by linarith))
    · have := abs_le.1 (hsp h1).2; linarith [this.2]

/-- The parts of the domain away from its rim and from a cone are compact. -/
theorem isCompact_part (h : IsFoldModel T B J V) {m : ℝ} (hm : m < 1) {F : Set (Susp Dbl)} (hF : IsClosed F) : IsCompact {z : dom h | rim V z ≤ m ∧ rd (V z) + tm (V z) ≤ m ∧ (z : Susp Dbl) ∈ F} := by
  have hπ := Real.pi_gt_three
  have c1 := continuous_rd.comp h.cont
  have c2 := continuous_tm.comp h.cont
  have hK : IsCompact {z : Susp Dbl | rim V z ≤ m ∧ rd (V z) + tm (V z) ≤ m ∧ z ∈ F} := by
    refine (h.isCompact_tube (δ := 1) (r := 1) (by linarith) (by linarith)).of_isClosed_subset
      ((isClosed_le ((c1.sub c2).max (continuous_const.mul c2)) continuous_const).inter ((isClosed_le (c1.add c2) continuous_const).inter hF)) ?_
    rintro z ⟨h1, h2, -⟩
    obtain ⟨h3, h4⟩ := max_le_iff.1 h1
    have h5 := rd_nonneg (V z)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 hK
  rintro z ⟨h1, h2, -⟩
  rw [Subtype.range_coe]; exact ⟨h1.trans_lt hm, h2.trans_lt hm⟩

/-- `Σ` has a regular point whose lifts are past time-like: near `v₁` (compare `GX.CollisionCauchy.hypRegion_nonempty`). -/
theorem hypRegion_false_nonempty (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) : (B.hypRegion false).Nonempty := by
  obtain ⟨g, ρ, hρ0, hV, hl⟩ := h.lifts
  let β : ℝ → Fin 3 → ℝ := fun t => ![t, 1 - 2 * t, t]
  have hβ : ∀ t, ∑ i, β t i = 1 := fun t => by simp [β, Fin.sum_univ_three]; ring
  let w : ℝ → Causal.Minkowski 2 := fun t => ∑ i, β t i • T.v i
  have hwc : Continuous w := by
    simp only [w, β, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    fun_prop
  have hw0 : w 0 = T.v 1 := by simp [w, β, Fin.sum_univ_three]
  have hopen : IsOpen {v : Causal.Minkowski 2 | Causal.Flat.IsFutureTimelike v} := by
    have : Continuous (Causal.Flat.minkQ : Causal.Minkowski 2 → ℝ) := by unfold Causal.Flat.minkQ; fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt this continuous_const)
  have h0 : -w 0 ∈ {v : Causal.Minkowski 2 | Causal.Flat.IsFutureTimelike v} := by
    rw [hw0]; have := T.u_future 1; rwa [HSTriangle.u, if_neg (by decide)] at this
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Causal.Flat.IsFutureTimelike (-w t) := (hwc.neg.continuousAt.eventually (hopen.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hpos : ∀ i, 0 < bc i (ofBary (β t)) := fun i => by
    rw [bc_ofBary (hβ t)]
    fin_cases i
    · exact ht2.1
    · show 0 < 1 - 2 * t; linarith [ht2.2]
    · exact ht2.1
  set y := mkD (ofBary (β t)) 1 with hy
  have hh : 0 < height y := height_mkD_pos hpos zero_le_one
  have hfold : T.foldV y = w t := by
    show ∑ i, bary y i • T.v i = ∑ i, β t i • T.v i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy, bary_mkD (fun i => (hpos i).le), bc_ofBary (hβ t)]
  have hsing : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  refine ⟨y, ?_, fun a ha hya => ?_⟩
  · rw [hsing]
    rintro ⟨i, hi⟩
    rw [← hi, height_vertex] at hh
    exact lt_irrefl _ hh
  · obtain ⟨k, hk, hkl⟩ := hl a ha
    have hyU : y ∈ U k := by rw [hk, devK_source] at hya; exact hya
    show Causal.Flat.IsFutureTimelike (-(a.lift y))
    have hc : (0 : ℝ) < ρ y := NNReal.coe_pos.2 (hρ0 y)
    rw [hkl y hyU, devV, if_pos hh.le, hfold, ← smul_neg]
    refine ⟨mul_pos hc ht1.1, ?_⟩
    rw [Causal.Flat.minkQ_smul]; exact mul_neg_of_pos_of_neg (pow_pos hc 2) ht1.2

/-- **To the vertex a causal curve comes**, in every open set (compare `GX.CollisionCauchy.exists_curve_of_vertex`). -/
theorem exists_curve_to_vertex (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) {N : Set (Susp Dbl)} (hN : IsOpen N) {x₀ : Susp Dbl}
    (hx₀ : x₀ ∈ (Susp.O : Set (Susp Dbl))) (hxN : x₀ ∈ N) :
    ∃ γ, (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ ∧ γ 1 = x₀ ∧ γ 0 ∉ (Susp.O : Set (Susp Dbl)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ N := by
  obtain ⟨y, hy⟩ := hypRegion_false_nonempty h hB
  obtain ⟨γ, hγ, h1, -⟩ := B.suspCone_subset_vRadial hx₀ false (y := Susp.mk (y, 1)) ⟨(y, 1), ⟨hy, (one_pos : (0 : ℝ≥0) < 1)⟩, rfl⟩
  have h1 : γ 1 = x₀ := h1
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs1 : γ 1 ∈ (B.kSuspStructure (-1)).sing := Or.inl (h1 ▸ hx₀)
  obtain ⟨hO, ε, hε, hcl⟩ := hγ.2.2 1 i1 hs1
  obtain ⟨ε', hε', hw⟩ := InextensibleCurves.exists_parWin (hγ.1 1 i1) (hN.mem_nhds (h1 ▸ hxN))
  obtain ⟨a, ha0, ha1, haε, haε'⟩ : ∃ a, 0 ≤ a ∧ a < 1 ∧ 1 - ε < a ∧ 1 - ε' < a :=
    ⟨max 0 (max (1 - ε / 2) (1 - ε' / 2)), le_max_left _ _, max_lt one_pos (max_lt (by linarith) (by linarith)),
      lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _)), lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hint : ∀ x ∈ (Susp.O : Set (Susp Dbl)), ¬ (B.kSuspStructure (-1)).IsSingLinePoint x := fun x hx =>
    (isInteraction_iff.1 (T.interaction.2 B hB hB' x hx).2.2.2.2.1).2
  have hc : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) fun s => γ (a + (1 - a) * s) :=
    ((B.isCurveV_of_isVCurve hint hγ).isCurve.mono fun _ _ => KLt.kle).comp_affine ha0 ha1 le_rfl
  refine ⟨_, hc, by simp [h1], fun h2 => ?_, fun s hs => hw _ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · simp only [mul_zero, add_zero] at h2
    exact not_klt_kBase_self (hcl a ⟨⟨by linarith, by linarith⟩, ha0, ha1.le⟩ 1 ⟨⟨by linarith, by linarith⟩, i1⟩ ha1 (Or.inr hO) _ _
      (Or.inr ⟨h2, rfl⟩) (Or.inr ⟨hO, rfl⟩))
  all_goals nlinarith [hs.1, hs.2]

theorem vertex_mem (h : IsFoldModel T B J V) {z : Susp Dbl} (hz : z ∈ (Susp.O : Set (Susp Dbl))) : z ∈ dom h := by
  show rim V z < 1 ∧ _
  rw [rim, h.vertex z hz, tm_zero, rd_zero]; norm_num

/-- **The domain is a spacetime with one interaction**, all its lines being particles, and every causal curve has the clause of record at the interaction. -/
theorem cone_facts (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) :
    IsSingularAdSSpacetime (dom h) (coneStr h) ∧ T2Space (dom h) ∧ SecondCountableTopology (dom h) ∧ HasParticleLines (coneStr h) ∧ HasClause (coneStr h) ∧
      ∀ z : dom h, (coneStr h).IsInteraction z ↔ (z : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) := by
  have hO : (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  obtain ⟨-, -, -, -, -, hone, ⟨Θ⟩⟩ := T.interaction.2 B hB hB' _ hO
  haveI := hone.spacetime.1.t2Space
  haveI : SecondCountableTopology (Susp Dbl) := Θ.secondCountableTopology
  haveI : Nonempty (dom h) := ⟨⟨_, vertex_mem h hO⟩⟩
  have hval := (B.kSuspStructure (-1)).isIsometricEmbedding_restrictOpens (dom h)
  have hint : ∀ z : dom h, (coneStr h).IsInteraction z ↔ (z : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) := fun z => by
    rw [show (coneStr h).IsInteraction z ↔ _ from isInteraction_iff_of_embedding hval z]
    refine ⟨fun hi => ?_, fun hz => ?_⟩
    · by_contra hz
      obtain ⟨L, _, Γ, Δ, k1, -⟩ := hone.particles z hi.1 fun e => hz (e ▸ hO)
      exact (isInteraction_iff.1 hi).2 ⟨hi.1, L, _, Γ, Δ, k1⟩
    · rw [Susp.eq_of_mem_O hz hO]; exact hone.interaction
  refine ⟨hone.spacetime.restrictOpens _, inferInstance, inferInstance, fun z hz hn => ?_, fun γ hγ => ⟨hγ, fun s hs hi => ?_⟩, hint⟩
  · obtain ⟨L, tL, Γ, Δ, k1, k2⟩ := hone.particles z hz fun e => hn ((hint z).2 (e ▸ hO))
    exact ⟨L, tL, Γ, Δ, k1.restrictOpens, k2⟩
  · have hγ' : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) (Subtype.val ∘ γ) := (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ
    have hπ := Real.pi_gt_three
    have hC : ∀ s : ℝ, |tm (V (γ s))| < Real.pi / 2 := fun s => by
      obtain ⟨k1, k2, k3, k4⟩ := mem_dom h (γ s).2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨φ, f1, f2, f3⟩ := hval
    refine ⟨Dbl, inferInstance, B, φ, f3, by rw [f2]; exact (hint _).1 hi, 1, one_pos, fun s₁ _ => f1 ▸ mem_univ _, fun s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂ => ?_⟩
    rw [f2] at hor hq₁ hq₂
    exact kle_of_vertex (γ := Subtype.val ∘ γ) h hB hB' hγ' h₁.2.1 h12 h₂.2.2 (fun u _ => hC u) hor hq₁ hq₂

/-- **A causal curve that stays in the closed future cone of the interaction is extensible**: in the past it has an end point, the interaction or not. -/
theorem extensible_future_cone (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (hcaus : (leCausality (coneStr h)).IsCausal) {I : Set ℝ} {c : ℝ → dom h}
    (hc : (leCausality (coneStr h)).CausalCurveIn ⊤ I c) (hF : ∀ s ∈ I, rd (V (c s)) ≤ tm (V (c s))) : (leCausality (coneStr h)).Extensible ⊤ I c := by
  obtain ⟨-, _, _, hL, -, hint⟩ := cone_facts h hB hB'
  have hO : (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  set o : dom h := ⟨_, vertex_mem h hO⟩ with ho
  have hI : (coneStr h).IsInteraction o := (hint o).2 hO
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → tm (V (c s)) ≤ tm (V (c s')) := fun s hs s' hs' hss => by
    by_cases e : c s = c s'
    · rw [e]
    · exact (step h hB hB' (hc.le_of_le hs hs' hss) e).1.le
  have hz : ∀ s ∈ I, tm (V (c s)) ≤ 0 → c s = o := fun s hs h1 => by
    have h2 := rd_nonneg (V (c s))
    have h3 := hF s hs
    exact Subtype.ext (Susp.eq_of_mem_O (mem_O_of_tm_rd h (show tm (V (c s)) = 0 by linarith) (show rd (V (c s)) = 0 by linarith)) hO)
  have hto : tm (V o) = 0 := by rw [h.vertex _ hO, tm_zero]
  obtain ⟨q, hq, hqne⟩ : ∃ q, (leCausality (coneStr h)).le ⊤ q o ∧ q ≠ o := by
    obtain ⟨γ, hγ, h0, h1, h2⟩ := exists_curve_to_vertex h hB hB' (dom h).isOpen hO (vertex_mem h hO)
    haveI : Nonempty (dom h) := ⟨o⟩
    obtain ⟨δ, hδ, h3⟩ := exists_lift ((B.kSuspStructure (-1)).isIsometricEmbedding_restrictOpens (dom h)) hγ fun s hs => ⟨⟨_, h2 s hs⟩, rfl⟩
    refine ⟨δ 0, (le_iff (by norm_num)).2 ⟨δ, hδ, fun _ _ => trivial, rfl, Subtype.ext ((h3 1 ⟨zero_le_one, le_rfl⟩).trans h0)⟩, fun e => h1 ?_⟩
    rw [← h3 0 ⟨le_rfl, zero_le_one⟩, e]; exact hO
  by_cases hv : ∃ s ∈ I, c s = o
  · obtain ⟨s₀, hs₀, hsv⟩ := hv
    refine GX.CauchyTrap.extensible_of_le_past CollisionCauchy.causallyArcConnected hcaus hc hq hqne fun N hN => ⟨s₀, hs₀, fun s hs hss => ?_⟩
    rw [hz s hs (by have := hmono s hs s₀ hs₀ hss; rwa [hsv, hto] at this)]; exact (leCausality (coneStr h)).le_refl hN
  push Not at hv
  have hpos : ∀ s ∈ I, 0 < tm (V (c s)) := fun s hs => not_le.1 fun h1 => hv s hs (hz s hs h1)
  by_cases hlim : ∀ a > 0, ∃ s ∈ I, tm (V (c s)) < a
  · have hno : ∀ b, ¬ IsLeast I b := fun b hb => by
      obtain ⟨s, hs, h1⟩ := hlim _ (hpos b hb.1)
      exact absurd (hmono b hb.1 s hs (hb.2 hs)) (not_le.2 h1)
    refine GX.CauchyTrap.extensible_of_le_past CollisionCauchy.causallyArcConnected hcaus hc hq hqne (le_of_tendsto_start (by norm_num) hI hc hno fun N hN => ?_)
    obtain ⟨ε, hε, h1⟩ := exists_tube_subset h ((dom h).isOpen.isOpenMap_subtype_val _ N.isOpen) hO ⟨o, hN, rfl⟩
    obtain ⟨s₀, hs₀, h2⟩ := hlim ε hε
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    have h3 := hmono s hs s₀ hs₀ hss
    obtain ⟨n, hn, h4⟩ := h1 (c s) (abs_le.2 ⟨by linarith [hpos s hs], by linarith⟩) (by linarith [hF s hs])
    rwa [← Subtype.ext h4]
  push Not at hlim
  obtain ⟨ℓ, hℓ, hle⟩ := hlim
  obtain ⟨s₁, hs₁⟩ := hc.nonempty
  have hnp : ∀ s ∈ I, ¬ rd (V (c s)) ≤ -tm (V (c s)) := fun s hs h1 => by linarith [hpos s hs, rd_nonneg (V (c s))]
  have hoff : ∀ s ∈ I, c s ∈ off (coneStr h) := fun s hs h1 => hv s hs (Subtype.ext (Susp.eq_of_mem_O ((hint _).1 h1) hO))
  set m := rd (V (c s₁)) + tm (V (c s₁)) with hm
  have hm1 : m < 1 := (mem_dom h (c s₁).2).2.2.1
  have hK := isCompact_part h hm1 (F := {z | ℓ ≤ tm (V z)}) (isClosed_le continuous_const (continuous_tm.comp h.cont))
  refine extensible_off hL (σ := fun z : dom h => tm (V z)) ((continuous_tm.comp h.cont).comp continuous_subtype_val) (fun x y hxy hne => (step h hB hB' hxy hne).1)
    hc hoff hK (fun z hz h4 => ?_) hs₁ (Or.inl fun s hs hss => ?_)
  · have h3 : ℓ ≤ tm (V z) := hz.2.2
    rw [h.vertex _ ((hint z).1 h4), tm_zero] at h3; linarith
  · have k1 : rd (V (c s)) + tm (V (c s)) ≤ m := by
      by_cases e : c s = c s₁
      · rw [e]
      · have := abs_le.1 ((step h hB hB' (hc.le_of_le hs hs₁ hss) e).2.2.2.2.1 (hnp s hs)).2; linarith [this.1]
    have k2 := hpos s hs
    have k3 := rd_nonneg (V (c s))
    exact ⟨max_le (by linarith) (by linarith), k1, hle s hs⟩

/-- **A causal curve that stays in the closed past cone of the interaction is extensible**, in the future. -/
theorem extensible_past_cone (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (hcaus : (leCausality (coneStr h)).IsCausal) {I : Set ℝ} {c : ℝ → dom h}
    (hc : (leCausality (coneStr h)).CausalCurveIn ⊤ I c) (hF : ∀ s ∈ I, rd (V (c s)) ≤ -tm (V (c s))) : (leCausality (coneStr h)).Extensible ⊤ I c := by
  obtain ⟨-, _, _, hL, -, hint⟩ := cone_facts h hB hB'
  have hO : (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  set o : dom h := ⟨_, vertex_mem h hO⟩ with ho
  have hI : (coneStr h).IsInteraction o := (hint o).2 hO
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → tm (V (c s)) ≤ tm (V (c s')) := fun s hs s' hs' hss => by
    by_cases e : c s = c s'
    · rw [e]
    · exact (step h hB hB' (hc.le_of_le hs hs' hss) e).1.le
  have hz : ∀ s ∈ I, 0 ≤ tm (V (c s)) → c s = o := fun s hs h1 => by
    have h2 := rd_nonneg (V (c s))
    have h3 := hF s hs
    exact Subtype.ext (Susp.eq_of_mem_O (mem_O_of_tm_rd h (show tm (V (c s)) = 0 by linarith) (show rd (V (c s)) = 0 by linarith)) hO)
  have hto : tm (V o) = 0 := by rw [h.vertex _ hO, tm_zero]
  obtain ⟨q, hq, hqne⟩ : ∃ q, (leCausality (coneStr h)).le ⊤ o q ∧ q ≠ o := by
    obtain ⟨γ, hγ, h0, h1, h2⟩ := exists_curve_of_vertex h hB hB' (dom h).isOpen hO (vertex_mem h hO)
    haveI : Nonempty (dom h) := ⟨o⟩
    obtain ⟨δ, hδ, h3⟩ := exists_lift ((B.kSuspStructure (-1)).isIsometricEmbedding_restrictOpens (dom h)) hγ fun s hs => ⟨⟨_, h2 s hs⟩, rfl⟩
    refine ⟨δ 1, (le_iff (by norm_num)).2 ⟨δ, hδ, fun _ _ => trivial, Subtype.ext ((h3 0 ⟨le_rfl, zero_le_one⟩).trans h0), rfl⟩, fun e => h1 ?_⟩
    rw [← h3 1 ⟨zero_le_one, le_rfl⟩, e]; exact hO
  by_cases hv : ∃ s ∈ I, c s = o
  · obtain ⟨s₀, hs₀, hsv⟩ := hv
    refine GX.CauchyTrap.extensible_of_le_future CollisionCauchy.causallyArcConnected hcaus hc hq hqne fun N hN => ⟨s₀, hs₀, fun s hs hss => ?_⟩
    rw [hz s hs (by have := hmono s₀ hs₀ s hs hss; rwa [hsv, hto] at this)]; exact (leCausality (coneStr h)).le_refl hN
  push Not at hv
  have hpos : ∀ s ∈ I, tm (V (c s)) < 0 := fun s hs => not_le.1 fun h1 => hv s hs (hz s hs h1)
  by_cases hlim : ∀ a < 0, ∃ s ∈ I, a < tm (V (c s))
  · have hno : ∀ b, ¬ IsGreatest I b := fun b hb => by
      obtain ⟨s, hs, h1⟩ := hlim _ (hpos b hb.1)
      exact absurd (hmono s hs b hb.1 (hb.2 hs)) (not_le.2 h1)
    refine GX.CauchyTrap.extensible_of_le_future CollisionCauchy.causallyArcConnected hcaus hc hq hqne (le_of_tendsto_interaction (by norm_num) hI hc hno fun N hN => ?_)
    obtain ⟨ε, hε, h1⟩ := exists_tube_subset h ((dom h).isOpen.isOpenMap_subtype_val _ N.isOpen) hO ⟨o, hN, rfl⟩
    obtain ⟨s₀, hs₀, h2⟩ := hlim (-ε) (by linarith)
    refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
    have h3 := hmono s₀ hs₀ s hs hss
    obtain ⟨n, hn, h4⟩ := h1 (c s) (abs_le.2 ⟨by linarith, by linarith [hpos s hs]⟩) (by linarith [hF s hs])
    rwa [← Subtype.ext h4]
  push Not at hlim
  obtain ⟨ℓ, hℓ, hle⟩ := hlim
  obtain ⟨s₁, hs₁⟩ := hc.nonempty
  have hoff : ∀ s ∈ I, c s ∈ off (coneStr h) := fun s hs h1 => hv s hs (Subtype.ext (Susp.eq_of_mem_O ((hint _).1 h1) hO))
  have hm1 : rim V (c s₁) < 1 := (c s₁).2.1
  have hK := isCompact_part h hm1 (F := {z | tm (V z) ≤ ℓ}) (isClosed_le (continuous_tm.comp h.cont) continuous_const)
  refine extensible_off hL (σ := fun z : dom h => tm (V z)) ((continuous_tm.comp h.cont).comp continuous_subtype_val) (fun x y hxy hne => (step h hB hB' hxy hne).1)
    hc hoff hK (fun z hz h4 => ?_) hs₁ (Or.inr fun s hs hss => ?_)
  · have h3 : tm (V z) ≤ ℓ := hz.2.2
    rw [h.vertex _ ((hint z).1 h4), tm_zero] at h3; linarith
  · have k1 : rim V (c s) ≤ rim V (c s₁) := by
      by_cases e : c s₁ = c s
      · rw [e]
      · exact (step h hB hB' (hc.le_of_le hs₁ hs hss) e).2.2.2.1
    have k2 : -2 * tm (V (c s₁)) ≤ rim V (c s₁) := le_max_right _ _
    exact ⟨k1, by linarith [hF s hs, hpos s₁ hs₁], hle s hs⟩

/-- A set closed in an open part, away from the frontier, is closed. -/
theorem isClosed_image_of_margin {M : Type*} [TopologicalSpace M] {G : Opens M} {S : Set G} (hS : IsClosed S) {f : M → ℝ} (hf : Continuous f) {a : ℝ}
    (h1 : ∀ x ∈ S, f x < a) (h2 : ∀ x, f x ≤ a → x ∈ G) : IsClosed (Subtype.val '' S : Set M) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have h3 : f x ≤ a := closure_minimal (s := Subtype.val '' S) (t := {x | f x ≤ a}) (by rintro _ ⟨y, hy, rfl⟩; exact (h1 y hy).le) (isClosed_le hf continuous_const) hx
  refine ⟨⟨x, h2 x h3⟩, hS.closure_subset (mem_closure_iff.2 fun O hO hxO => ?_), rfl⟩
  obtain ⟨_, ⟨o, ho, rfl⟩, y, hy, e⟩ := mem_closure_iff.1 hx _ (G.isOpen.isOpenMap_subtype_val O hO) ⟨_, hxO, rfl⟩
  exact ⟨o, ho, Subtype.ext e ▸ hy⟩

/-- **A Cauchy surface before the interaction**: near `{before = 0}`, the level `t = −1/3` in the past cone of the interaction, bent up to the corner of the domain. -/
theorem exists_cauchy_before (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) :
    ∃ S : Set (dom h), IsCauchySurfaceV (coneStr h) S ∧ ∀ x, (coneStr h).IsInteraction x → x ∉ reached false (coneStr h) S := by
  obtain ⟨hM, _, _, hL, hV, hint⟩ := cone_facts h hB hB'
  have cr : Continuous fun z : dom h => rd (V z) := (continuous_rd.comp h.cont).comp continuous_subtype_val
  have ct : Continuous fun z : dom h => tm (V z) := (continuous_tm.comp h.cont).comp continuous_subtype_val
  have hst := fun x y hxy hne => step h hB hB' (x := x) (y := y) hxy hne
  have hcaus : (leCausality (coneStr h)).IsCausal := fun x y h1 h2 => by
    by_contra hne
    exact absurd (hst x y h1 hne).1 (not_lt.2 (hst y x h2 (Ne.symm hne)).1.le)
  have hD := fun z : dom h => mem_dom h z.2
  have hvt : ∀ x : dom h, (coneStr h).IsInteraction x → tm (V x) = 0 ∧ rd (V x) = 0 := fun x hx => by rw [h.vertex _ ((hint x).1 hx), tm_zero, rd_zero]; exact ⟨rfl, rfl⟩
  set G : Opens (dom h) := ⟨{z | tm (V z) < rd (V z)}, isOpen_lt ct cr⟩ with hGdef
  have hGm : ∀ z : G, tm (V z) < rd (V z) := fun z => z.2
  have hG := hL.restrictOpens (O := G) fun x hx hi => by have h1 : tm (V x) < rd (V x) := hx; rw [(hvt x hi).1, (hvt x hi).2] at h1; exact lt_irrefl _ h1
  have hKc : ∀ {m ℓ : ℝ}, m < 1 → ℓ < 0 → IsCompact (Subtype.val ⁻¹' {z : dom h | rim V z ≤ m ∧ rd (V z) + tm (V z) ≤ m ∧ (z : Susp Dbl) ∈ {z | tm (V z) - rd (V z) ≤ ℓ}} : Set G) := fun {m ℓ} hm hℓ => by
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 (isCompact_part h hm (isClosed_le ((continuous_tm.comp h.cont).sub (continuous_rd.comp h.cont)) continuous_const))
    rintro z ⟨-, -, h3⟩
    have h3 : tm (V z) - rd (V z) ≤ ℓ := h3
    rw [Subtype.range_coe]; show tm (V z) < rd (V z); linarith
  haveI : Nonempty (dom h) := ⟨⟨_, vertex_mem h (show (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) from rfl)⟩⟩
  have hσ : Continuous fun z : dom h => before V z := ((continuous_const.mul ct).add continuous_const).min (((continuous_const.mul ct).add continuous_const).sub cr)
  obtain ⟨S, hS, hSO⟩ : ∃ S : Set G, IsCauchySurfaceV ((coneStr h).restrictOpens G) S ∧ S ⊆ {x : G | tm (V x) - rd (V x) < -(1 / 4)} := by
    refine exists_cauchy_level (A := coneStr h) (G := G) hG hσ (fun x y hxy hne => (hst x y hxy hne).2.1) (fun I c hc hn => ?_) (fun I c hc hn => ?_)
      (O := {x : G | tm (V x) - rd (V x) < -(1 / 4)}) (isOpen_lt ((ct.sub cr).comp continuous_subtype_val) continuous_const) fun x hx => ?_
    · have hle : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → (c s : dom h) = c s' ∨ _ := fun s hs s' hs' hss => by
        by_cases e : (c s : dom h) = c s'
        · exact Or.inl e
        · exact Or.inr (hst _ _ (le_val hG (hc.le_of_le hs hs' hss)) e)
      have hn' : ∀ s ∈ I, 0 ≤ 3 * tm (V (c s)) + 1 ∧ 0 ≤ 2 * tm (V (c s)) + 1 - rd (V (c s)) := fun s hs => le_min_iff.1 (hn s hs)
      by_cases hA : ∃ s ∈ I, rd (V (c s)) ≤ -tm (V (c s))
      · obtain ⟨s₁, hs₁, h1⟩ := hA
        have ht : tm (V (c s₁)) < 0 := by linarith [hGm (c s₁), rd_nonneg (V (c s₁))]
        refine ⟨s₁, hs₁, _, hKc (m := 2 / 3) (by norm_num) ht, fun s hs hss => ?_⟩
        have h2 : rd (V (c s)) ≤ -tm (V (c s)) ∧ tm (V (c s)) ≤ tm (V (c s₁)) := by
          rcases hle s hs s₁ hs₁ hss with e | e
          · rw [e]; exact ⟨h1, le_rfl⟩
          · exact ⟨by by_contra h2; exact (e.2.2.2.2.1 h2).1 h1, e.1.le⟩
        have h3 := (hn' s hs).1
        have h4 := rd_nonneg (V (c s))
        exact ⟨max_le (by linarith) (by linarith), by linarith, by show tm (V (c s)) - rd (V (c s)) ≤ _; linarith⟩
      push Not at hA
      by_cases hB1 : ∃ s ∈ I, tm (V (c s)) < 0
      · obtain ⟨s₁, hs₁, h1⟩ := hB1
        refine ⟨s₁, hs₁, _, hKc (m := 1 + tm (V (c s₁))) (by linarith) h1, fun s hs hss => ?_⟩
        have h2 : tm (V (c s)) ≤ tm (V (c s₁)) := by
          rcases hle s hs s₁ hs₁ hss with e | e
          · rw [e]
          · exact e.1.le
        have h3 := hn' s hs
        have h4 := rd_nonneg (V (c s))
        have h5 := hA s hs
        exact ⟨max_le (by linarith) (by linarith), by linarith, by show tm (V (c s)) - rd (V (c s)) ≤ _; linarith⟩
      push Not at hB1
      obtain ⟨s₁, hs₁⟩ := hc.nonempty
      refine ⟨s₁, hs₁, _, hKc (m := rd (V (c s₁)) + tm (V (c s₁))) (hD (c s₁)).2.2.1 (ℓ := tm (V (c s₁)) - rd (V (c s₁))) (by linarith [hGm (c s₁)]), fun s hs hss => ?_⟩
      have h2 : |rd (V (c s₁)) - rd (V (c s))| ≤ tm (V (c s₁)) - tm (V (c s)) := by
        rcases hle s hs s₁ hs₁ hss with e | e
        · rw [e]; simp
        · exact (e.2.2.2.2.1 (not_le.2 (hA s hs))).2
      have h3 := abs_le.1 h2
      have h4 := hB1 s hs
      have h5 := rd_nonneg (V (c s))
      exact ⟨max_le (by linarith) (by linarith), by linarith, by show tm (V (c s)) - rd (V (c s)) ≤ _; linarith⟩
    · obtain ⟨s₁, hs₁⟩ := hc.nonempty
      refine ⟨s₁, hs₁, _, hKc (m := rim V (c s₁)) (c s₁).1.2.1 (ℓ := -(1 / 3)) (by norm_num), fun s hs hss => ?_⟩
      have h2 : rim V (c s) ≤ rim V (c s₁) := by
        by_cases e : (c s₁ : dom h) = c s
        · rw [e]
        · exact (hst _ _ (le_val hG (hc.le_of_le hs₁ hs hss)) e).2.2.2.1
      obtain ⟨k1, k2, k3, k4⟩ := hD (c s)
      have k5 : rd (V (c s)) - tm (V (c s)) ≤ rim V (c s) := le_max_left _ _
      rcases min_le_iff.1 (hn s hs) with h3 | h3
      · exact ⟨h2, by linarith, by show tm (V (c s)) - rd (V (c s)) ≤ _; linarith⟩
      · exact ⟨h2, by linarith, by show tm (V (c s)) - rd (V (c s)) ≤ _; linarith⟩
    · obtain ⟨k1, k2, k3, k4⟩ := hD x
      have hx : min (3 * tm (V x) + 1) (2 * tm (V x) + 1 - rd (V x)) = 0 := hx
      show tm (V x) - rd (V x) < -(1 / 4)
      rcases min_choice (3 * tm (V x) + 1) (2 * tm (V x) + 1 - rd (V x)) with e | e <;> rw [e] at hx <;> linarith
  have hne : Nonempty G := by
    obtain ⟨γ, hγ, h0, h1, h2⟩ := exists_curve_to_vertex h hB hB' (dom h).isOpen (show (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) from rfl) (vertex_mem h rfl)
    refine ⟨⟨⟨γ 0, h2 0 ⟨le_rfl, zero_le_one⟩⟩, ?_⟩⟩
    show tm (V (γ 0)) < rd (V (γ 0))
    by_contra hn
    push Not at hn
    have hC : ∀ s ∈ Icc (0 : ℝ) 1, |tm (V (γ s))| < Real.pi / 2 := fun s hs => by
      obtain ⟨k1, k2, k3, k4⟩ := mem_dom h (h2 s hs)
      have := Real.pi_gt_three
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have h3 := time_strict h hB hB' hγ le_rfl le_rfl hC ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => h1 (by rw [← e, h0]; rfl)⟩
    rw [h0, h.vertex (Susp.mk (HSTri.vertex 0, 0)) rfl, tm_zero] at h3
    linarith [rd_nonneg (V (γ 0))]
  refine ⟨_, isCauchySurfaceV_of_part true hG hS (isClosed_image_of_margin hS.1.1 (ct.sub cr) (a := -(1 / 4)) (fun x hx => hSO hx) fun x hx => by show tm (V x) < rd (V x); linarith) (fun γ hγ h1 => ?_) (fun I c hc => ?_), fun x hx hr => ?_⟩
  · by_contra h0
    have h0 : rd (V (γ 0)) ≤ tm (V (γ 0)) := not_lt.1 h0
    have h1 : tm (V (γ 1)) < rd (V (γ 1)) := h1
    by_cases e : γ 0 = γ 1
    · rw [e] at h0; linarith
    · linarith [(hst _ _ (le_of_dir true hγ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one) e).2.2.2.2.2 h0]
  · by_contra hn
    push Not at hn
    have e : (coneStr h).IsCurveV (KLe (-1)) = (coneStr h).IsCurve (KLe (-1)) := funext fun γ => propext ⟨fun h => h.isCurve, hV γ⟩
    rw [e, isInextendibleFor_iff] at hc
    have hc' := (inextensible_iff (A := coneStr h) (by norm_num)).2 hc
    exact hc'.2 (extensible_future_cone h hB hB' hcaus hc'.1 fun s hs => not_lt.1 (hn s hs))
  · obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := (mem_reached_iff hV false).1 hr
    have h1 : (leCausality (coneStr h)).le ⊤ x s := h1
    have h2 := hvt x hx
    by_cases e : x = s
    · have := hGm s; rw [← e, h2.1, h2.2] at this; exact lt_irrefl _ this
    · linarith [(hst _ _ h1 e).2.2.2.2.2 (by rw [h2.1, h2.2]), hGm s]

/-- **A Cauchy surface after the interaction**: near `{after = 0}`, that is `2t + σ = 1`. -/
theorem exists_cauchy_after (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) :
    ∃ S : Set (dom h), IsCauchySurfaceV (coneStr h) S ∧ ∀ x, (coneStr h).IsInteraction x → x ∉ reached true (coneStr h) S := by
  obtain ⟨hM, _, _, hL, hV, hint⟩ := cone_facts h hB hB'
  have cr : Continuous fun z : dom h => rd (V z) := (continuous_rd.comp h.cont).comp continuous_subtype_val
  have ct : Continuous fun z : dom h => tm (V z) := (continuous_tm.comp h.cont).comp continuous_subtype_val
  have hst := fun x y hxy hne => step h hB hB' (x := x) (y := y) hxy hne
  have hcaus : (leCausality (coneStr h)).IsCausal := fun x y h1 h2 => by
    by_contra hne
    exact absurd (hst x y h1 hne).1 (not_lt.2 (hst y x h2 (Ne.symm hne)).1.le)
  have hD := fun z : dom h => mem_dom h z.2
  have hvt : ∀ x : dom h, (coneStr h).IsInteraction x → tm (V x) = 0 ∧ rd (V x) = 0 := fun x hx => by rw [h.vertex _ ((hint x).1 hx), tm_zero, rd_zero]; exact ⟨rfl, rfl⟩
  set G : Opens (dom h) := ⟨{z | -tm (V z) < rd (V z)}, isOpen_lt ct.neg cr⟩ with hGdef
  have hGm : ∀ z : G, -tm (V z) < rd (V z) := fun z => z.2
  have hG := hL.restrictOpens (O := G) fun x hx hi => by have h1 : -tm (V x) < rd (V x) := hx; rw [(hvt x hi).1, (hvt x hi).2] at h1; norm_num at h1
  have hKc : ∀ {m ℓ : ℝ}, m < 1 → 0 < ℓ → IsCompact (Subtype.val ⁻¹' {z : dom h | rim V z ≤ m ∧ rd (V z) + tm (V z) ≤ m ∧ (z : Susp Dbl) ∈ {z | ℓ ≤ rd (V z) + tm (V z)}} : Set G) := fun {m ℓ} hm hℓ => by
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 (isCompact_part h hm (isClosed_le continuous_const ((continuous_rd.comp h.cont).add (continuous_tm.comp h.cont))))
    rintro z ⟨-, -, h3⟩
    have h3 : ℓ ≤ rd (V z) + tm (V z) := h3
    rw [Subtype.range_coe]; show -tm (V z) < rd (V z); linarith
  haveI : Nonempty (dom h) := ⟨⟨_, vertex_mem h (show (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) from rfl)⟩⟩
  have hσ : Continuous fun z : dom h => after V z := (ct.sub continuous_const).max (((continuous_const.mul ct).sub continuous_const).add cr)
  obtain ⟨S, hS, hSO⟩ : ∃ S : Set G, IsCauchySurfaceV ((coneStr h).restrictOpens G) S ∧ S ⊆ {x : G | -(rd (V x) + tm (V x)) < -(1 / 4)} := by
    refine exists_cauchy_level (A := coneStr h) (G := G) hG hσ (fun x y hxy hne => (hst x y hxy hne).2.2.1) (fun I c hc hn => ?_) (fun I c hc hn => ?_)
      (O := {x : G | -(rd (V x) + tm (V x)) < -(1 / 4)}) (isOpen_lt ((cr.add ct).neg.comp continuous_subtype_val) continuous_const) fun x hx => ?_
    · obtain ⟨s₁, hs₁⟩ := hc.nonempty
      obtain ⟨-, -, j3, j4⟩ := hD (c s₁)
      refine ⟨s₁, hs₁, _, hKc (m := rd (V (c s₁)) + tm (V (c s₁))) j3 (ℓ := 1 - tm (V (c s₁))) (by linarith), fun s hs hss => ?_⟩
      have h2 : |rd (V (c s₁)) - rd (V (c s))| ≤ tm (V (c s₁)) - tm (V (c s)) := by
        by_cases e : (c s : dom h) = c s₁
        · rw [e]; simp
        · exact ((hst _ _ (le_val hG (hc.le_of_le hs hs₁ hss)) e).2.2.2.2.1 (not_le.2 (hGm (c s)))).2
      have h3 := abs_le.1 h2
      obtain ⟨k1, k2, k3, k4⟩ := hD (c s)
      have h5 : 0 ≤ 2 * tm (V (c s)) - 1 + rd (V (c s)) := (le_max_iff.1 (hn s hs)).resolve_left fun h => by linarith
      have h6 := abs_nonneg (rd (V (c s₁)) - rd (V (c s)))
      exact ⟨max_le (by linarith) (by linarith), by linarith, by show _ ≤ rd (V (c s)) + tm (V (c s)); linarith⟩
    · have hn' : ∀ s ∈ I, 2 * tm (V (c s)) - 1 + rd (V (c s)) ≤ 0 := fun s hs => (max_le_iff.1 (hn s hs)).2
      have hle : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → |rd (V (c s')) - rd (V (c s))| ≤ tm (V (c s')) - tm (V (c s)) ∧ rim V (c s') ≤ rim V (c s) := fun s hs s' hs' hss => by
        by_cases e : (c s : dom h) = c s'
        · rw [e]; simp
        · have := hst _ _ (le_val hG (hc.le_of_le hs hs' hss)) e
          exact ⟨(this.2.2.2.2.1 (not_le.2 (hGm (c s)))).2, this.2.2.2.1⟩
      by_cases hA : ∃ s ∈ I, 0 < tm (V (c s))
      · obtain ⟨s₁, hs₁, h1⟩ := hA
        refine ⟨s₁, hs₁, _, hKc (m := 1 - tm (V (c s₁))) (by linarith) (ℓ := rd (V (c s₁)) + tm (V (c s₁))) (by linarith [hGm (c s₁)]), fun s hs hss => ?_⟩
        have h3 := abs_le.1 (hle s₁ hs₁ s hs hss).1
        have h6 := (abs_nonneg _).trans (hle s₁ hs₁ s hs hss).1
        have h4 := hn' s hs
        have h5 := rd_nonneg (V (c s))
        exact ⟨max_le (by linarith) (by linarith), by linarith, by show _ ≤ rd (V (c s)) + tm (V (c s)); linarith⟩
      push Not at hA
      obtain ⟨s₁, hs₁⟩ := hc.nonempty
      refine ⟨s₁, hs₁, _, hKc (m := rim V (c s₁)) (c s₁).1.2.1 (ℓ := rd (V (c s₁)) + tm (V (c s₁))) (by linarith [hGm (c s₁)]), fun s hs hss => ?_⟩
      have h3 := abs_le.1 (hle s₁ hs₁ s hs hss).1
      have h4 := (hle s₁ hs₁ s hs hss).2
      have h5 : rd (V (c s)) - tm (V (c s)) ≤ rim V (c s) := le_max_left _ _
      exact ⟨h4, by linarith [hA s hs], by show _ ≤ rd (V (c s)) + tm (V (c s)); linarith⟩
    · obtain ⟨k1, k2, k3, k4⟩ := hD x
      have hx : max (tm (V x) - 1) (2 * tm (V x) - 1 + rd (V x)) = 0 := hx
      show -(rd (V x) + tm (V x)) < -(1 / 4)
      rcases max_choice (tm (V x) - 1) (2 * tm (V x) - 1 + rd (V x)) with e | e <;> rw [e] at hx <;> linarith
  have hne : Nonempty G := by
    obtain ⟨γ, hγ, h0, h1, h2⟩ := exists_curve_of_vertex h hB hB' (dom h).isOpen (show (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) from rfl) (vertex_mem h rfl)
    refine ⟨⟨⟨γ 1, h2 1 ⟨zero_le_one, le_rfl⟩⟩, ?_⟩⟩
    show -tm (V (γ 1)) < rd (V (γ 1))
    have hC : ∀ s ∈ Icc (0 : ℝ) 1, |tm (V (γ s))| < Real.pi / 2 := fun s hs => by
      obtain ⟨k1, k2, k3, k4⟩ := mem_dom h (h2 s hs)
      have := Real.pi_gt_three
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have h3 := time_strict h hB hB' hγ le_rfl le_rfl hC ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => h1 (by rw [e, h0]; rfl)⟩
    rw [h0, h.vertex (Susp.mk (HSTri.vertex 0, 0)) rfl, tm_zero] at h3
    linarith [rd_nonneg (V (γ 1))]
  refine ⟨_, isCauchySurfaceV_of_part false hG hS (isClosed_image_of_margin hS.1.1 (cr.add ct).neg (a := -(1 / 4)) (fun x hx => hSO hx) fun x hx => by
    have hx : -(rd (V x) + tm (V x)) ≤ -(1 / 4) := hx
    show -tm (V x) < rd (V x); linarith) (fun γ hγ h1 => ?_) (fun I c hc => ?_), fun x hx hr => ?_⟩
  · have h1 : -tm (V (γ 1)) < rd (V (γ 1)) := h1
    show -tm (V (γ 0)) < rd (V (γ 0))
    by_cases e : γ 1 = γ 0
    · rw [← e]; exact h1
    · exact not_le.1 ((hst _ _ (le_of_dir false hγ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one) e).2.2.2.2.1 (not_le.2 h1)).1
  · by_contra hn
    push Not at hn
    have e : (coneStr h).IsCurveV (KLe (-1)) = (coneStr h).IsCurve (KLe (-1)) := funext fun γ => propext ⟨fun h => h.isCurve, hV γ⟩
    rw [e, isInextendibleFor_iff] at hc
    have hc' := (inextensible_iff (A := coneStr h) (by norm_num)).2 hc
    exact hc'.2 (extensible_past_cone h hB hB' hcaus hc'.1 fun s hs => not_lt.1 (hn s hs))
  · obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := (mem_reached_iff hV true).1 hr
    have h1 : (leCausality (coneStr h)).le ⊤ (s : dom h) x := h1
    have h2 := hvt x hx
    by_cases e : (s : dom h) = x
    · have := hGm s; rw [e, h2.1, h2.2] at this; norm_num at this
    · exact ((hst _ _ h1 e).2.2.2.2.1 (not_le.2 (hGm s))).1 (by rw [h2.1, h2.2, neg_zero])

/-- **Instance**: every triangle `T` with vertices `v₀ ∈ ℍ²₊`, `v₁, v₂ ∈ ℍ²₋` gives a spacetime `M` that has all the hypotheses of `exists_unique_maximal` at once, with one interaction, `p₀`, a Cauchy surface
before it and one after it. `M` is a neighbourhood of the vertex of `e(Σ)`, `Σ` the double of `T`; two particles come to `p₀` and one leaves it. The Cauchy surfaces are not compact. -/
theorem instance_maximal (T : HSTriangle) : ∃ (M : Type) (_ : TopologicalSpace M) (_ : Nonempty M) (_ : SecondCountableTopology M) (A : SingularKStructure (-1) M) (p₀ : M) (S₁ S₂ : Set M),
    IsOneInteractionSpacetime A p₀ ∧ HasParticleLines A ∧ HasClause A ∧ IsCauchySurfaceV A S₁ ∧ IsCauchySurfaceV A S₂ ∧ (∀ x, A.IsInteraction x ↔ x = p₀) ∧
      (∀ x, A.IsInteraction x → x ∉ reached false A S₁) ∧ (∀ x, A.IsInteraction x → x ∉ reached true A S₂) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (𝒳 : SingularKStructure (-1) X) (i : M → X), IsExtensionNoNew A S₂ 𝒳 i ∧ IsMaximalNoNew 𝒳 (i '' S₂) := by
  obtain ⟨B, hB, hB'⟩ := T.interaction.1
  haveI : Fact (0 < 2 * T.angle 0) := ⟨by linarith [(T.angle_mem 0).1]⟩
  obtain ⟨J, V, h⟩ := exists_foldModel T hB hB' (θ := 2 * T.angle 0) rfl
  obtain ⟨hM, _, _, hL, hV, hint⟩ := cone_facts h hB hB'
  obtain ⟨S₁, hS₁, h₁⟩ := exists_cauchy_before h hB hB'
  obtain ⟨S₂, hS₂, h₂⟩ := exists_cauchy_after h hB hB'
  have hO : (Susp.mk (HSTri.vertex 0, 0) : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  haveI hne : Nonempty (dom h) := ⟨⟨_, vertex_mem h hO⟩⟩
  have hp : ∀ x : dom h, (coneStr h).IsInteraction x ↔ x = ⟨_, vertex_mem h hO⟩ := fun x => (hint x).trans ⟨fun hx => Subtype.ext (Susp.eq_of_mem_O hx hO), fun e => by rw [e]; exact hO⟩
  obtain ⟨X, _, 𝒳, i, k1, k2, -⟩ := exists_unique_maximal hM hL hV hS₁ hS₂ h₁ h₂ hS₂
  exact ⟨dom h, inferInstance, hne, inferInstance, coneStr h, ⟨_, vertex_mem h hO⟩, S₁, S₂, ⟨hM, (hp _).2 rfl, fun x hx hn => hL x hx fun hi => hn ((hp x).1 hi)⟩, hL, hV, hS₁, hS₂, hp, h₁, h₂,
    X, _, 𝒳, i, k1, k2⟩

end Cone

end GX.InteractionMaximal
