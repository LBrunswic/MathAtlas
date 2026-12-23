import GX.BBS.HSPosposBoth
import GX.BBS.HSPosposIso

/-!
# The pospos surgery in both de Sitter components, completed: a compact singular HS-surface with exactly four singular points, whose regular part is DEC-297's surface

Research target `T-bbs-pospos-both-complete` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N60 § 1, N61 § 4): the completion at its four apices of `GX.PosposBoth.S₂ hζ λ`, the surface of
record of DEC-297 for the necessity claim of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171). **No label is marked**: `bbsrem:pospos`
claims the closed leaves of the positive surgery, that every leaf of the negative one joins the two
boundary components, its causality, and the necessity of positivity in `bbsprop:hyphyp`, none of
which this file proves. 0 `sorry`, standard axioms only.

> Pick up a photon $x$ in the past boundary of one of these de Sitter components $T$, and let $L$ be
> the leaf of $\cF_{1}$ accumulating in the past to $x$. Then $L$ accumulates in the future to a
> point $y$ in the future boundary component. Cut along $L$, and glue back by a parabolic isometry
> fixing $x$ and $y$. (l.2165–2167)

## Main declarations (namespace `GX.PosposBothComplete`)

* **General** (`doubleMap`, `isIsoEmbedding_doubleMap`, `doubleMap_T`, `range_doubleMap`): an
  embedding of structures `φ : Y → Y'` with `φ ∘ k = k'` induces, `φ` on each copy, an embedding of
  structures of the τ-doubles `GX.TauDouble.double`, commuting with their symmetries.
* **The space** (any `D : GX.PosposComplete.CutChart C baseU`, any `ζ > 0`): `Y`, the completed
  surface `D.completed` minus the closed leaf `D.ι₁ '' τK`; `kY : M₀ → Y`, `m ↦ D.ι₁ m`, an
  embedding of structures (`isIsoEmbedding_kY`); `Sbar` on `SbarSpace`, the τ-double of `Y`.
* **(1)** `t2Space_Sbar`, `compactSpace_Sbar`: `S̄₂` is Hausdorff and compact; both from one open
  `U ⊇ K` with `U ∩ τU = ∅` (`exists_sepOpen`, `separation_bar`).
* **(2)** `Sbar_sing`, `apices_distinct`, `Sbar_sing_ncard`: the singular set is
  `{x̄₁, ȳ₁, x̄₂, ȳ₂}` (`x₁`, `y₁`, `x₂`, `y₂`), four distinct points; `isApexLink_apices`: linked by
  `C` at `x̄₁`, `x̄₂`, by `C.antipode` at `ȳ₁`, `ȳ₂`; `isSingularHSSurface_Sbar`;
  `noHighDegree_Sbar`: no singularity of degree `≥ 4` when `C` has degree `< 4`.
* **(3)** `isIso_Tbar`, `Tbar_apices`: the swap of the two copies is an HS-automorphism (an
  involution, by `GX.TauDouble.T_T`) exchanging `x̄₁ ↔ x̄₂` and `ȳ₁ ↔ ȳ₂`. `Sbar_spec`: (1)–(3).
* **(4)** `IsCopyIso.exists_iso`: from an HS-isomorphism `Φ` of the surgered surface onto the
  completed surface minus `{x̄, ȳ}`, the identity on `M₁` (`IsCopyIso`), an HS-isomorphism `Ψ` of
  `S₂ hζ λ`, with source `univ`, onto `S̄₂` minus its four apices, equal to `Φ` on each copy and
  commuting with the two swaps.
* **Headline** `pospos_both_complete` (every `ζ > 0`, every `λ ≠ 0`): the link of `P_λ`, its type, a
  cut chart `D`, and (1)–(4) for it. **Instance** `both_complete_one_instance`: `ζ = 1`, at `λ = −1`
  and at `λ = 1`.

## Hypothesis checklist

| roadmap (T-bbs-pospos-both-complete) / DEC-297 | here |
|---|---|
| any `D : CutChart C baseU`, `ζ > 0` | ✓ carried, `Sbar` and (1)–(3) |
| `C` of degree `< 4` | ✓ carried by `noHighDegree_Sbar` and `Sbar_spec`; ⚠ weakened elsewhere: not assumed for the rest of (1)–(3) |
| (1) Hausdorff, compact | ✓ `t2Space_Sbar`, `compactSpace_Sbar` |
| (2) four distinct singular points, their links, `IsSingularHSSurface`, no `HasHighDegreeAt` | ✓ `Sbar_sing`, `apices_distinct`, `Sbar_sing_ncard`, `isApexLink_apices`, `isSingularHSSurface_Sbar`, `noHighDegree_Sbar` |
| (3) the swap an HS-automorphism, an involution, exchanging the apices | ✓ `Sbar_spec` |
| (4) `λ ≠ 0`, the `D`, `Φ` of `pospos_complete_iso`; the iso, onto `S̄₂.singᶜ`, commuting with the swaps; the types | ✓ `pospos_both_complete`; the hypotheses on `Φ` are the structure `IsCopyIso`, met for every `λ ≠ 0` in `pospos_both_complete` |
| instance `ζ = 1`, `λ = −1` and `λ = 1` | ✓ `both_complete_one_instance` |

## SCOPE (disclosed)

* **(a) A definitional choice, not a reading.** `S̄₂` is presented as the τ-double of the completed
  surface of `GX.BBS.HSPosposComplete` (N61 § 4), whose definitional choice (its SCOPE (a)) stands;
  (4) proves that off its four apices it is DEC-297's surface.
* **(b) The cut chart.** `S̄₂` depends on the cut chart `D`; for each `λ ≠ 0` one is given, and two
  different `D` are not compared. `λ = 0` is excluded: `pospos_complete_iso` assumes `λ ≠ 0`.
* **(c) The sign.** Which sign of `λ` is the printed « negative way » (l.2169) is not decided.
* **(d) Not here.** The causality, the regions and the positivity of `S̄₂`
  (T-bbs-pospos-both-assembly), and the necessity claim of `bbsprop:hyphyp`.
* **(e) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`SeparatedNhds.of_isCompact_isCompact`, `IsInducing.isCompact_preimage_iff`,
`Set.ncard_insert_of_notMem`; builds on the strict `GX.BBS.HSPosposBoth` (`TauDouble`, `M₀`, `σ`,
`S₂`), `GX.BBS.HSPosposIso` (`pospos_complete_iso`, `ι₁C_ne_ι₂C`) and through them
`GX.BBS.HSPosposComplete` (`CutChart`), `GX.BBS.HSPosposLink` (`pospos_link`),
`GX.BBS.KStructureFamilyGlue`; lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

namespace PosposBothComplete

/-! ## 1. The τ-double is functorial -/

section Functor

open TauDouble

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]
variable {W Y Y' : Type*} [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Y']
  {B : SingularChartStructure G X W} {A : SingularChartStructure G X Y}
  {A' : SingularChartStructure G X Y'} {k : W → Y} {k' : W → Y'} {σ : W → W} {φ : Y → Y'}

omit [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Y'] in
theorem doubleMap_compat (hφk : ∀ w, φ (k w) = k' w) (w : W) :
    (Causal.Gluing.ι₁ k' (k' ∘ σ) ∘ φ) (k w) = (Causal.Gluing.ι₂ k' (k' ∘ σ) ∘ φ) ((k ∘ σ) w) := by
  show Causal.Gluing.ι₁ k' (k' ∘ σ) (φ (k w)) = Causal.Gluing.ι₂ k' (k' ∘ σ) (φ (k (σ w)))
  rw [hφk, hφk]
  exact ι₁_k w

/-- **`φ` on each copy**: the map of τ-doubles induced by `φ : Y → Y'` with `φ ∘ k = k'`. -/
def doubleMap (hφk : ∀ w, φ (k w) = k' w) :
    Causal.Gluing k (k ∘ σ) → Causal.Gluing k' (k' ∘ σ) :=
  Causal.Gluing.desc (Causal.Gluing.ι₁ k' (k' ∘ σ) ∘ φ) (Causal.Gluing.ι₂ k' (k' ∘ σ) ∘ φ)
    (doubleMap_compat hφk)

omit [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Y'] in
theorem doubleMap_ι₁ (hφk : ∀ w, φ (k w) = k' w) (y : Y) :
    doubleMap (σ := σ) hφk (Causal.Gluing.ι₁ k (k ∘ σ) y) = Causal.Gluing.ι₁ k' (k' ∘ σ) (φ y) :=
  rfl

omit [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Y'] in
theorem doubleMap_ι₂ (hφk : ∀ w, φ (k w) = k' w) (y : Y) :
    doubleMap (σ := σ) hφk (Causal.Gluing.ι₂ k (k ∘ σ) y) = Causal.Gluing.ι₂ k' (k' ∘ σ) (φ y) :=
  rfl

omit [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Y'] in
/-- **It commutes with the symmetries `T`.** -/
theorem doubleMap_T (hφk : ∀ w, φ (k w) = k' w) (hσσ : ∀ w, σ (σ w) = w)
    (z : Causal.Gluing k (k ∘ σ)) :
    doubleMap (σ := σ) hφk (T hσσ z) = T hσσ (doubleMap (σ := σ) hφk z) := by
  rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl

omit [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace Y'] in
/-- **Its range**: the two copies of the range of `φ`. -/
theorem range_doubleMap (hφk : ∀ w, φ (k w) = k' w) :
    range (doubleMap (σ := σ) hφk) = Causal.Gluing.ι₁ k' (k' ∘ σ) '' range φ ∪
      Causal.Gluing.ι₂ k' (k' ∘ σ) '' range φ := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rcases Causal.Gluing.exists_ι x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨φ y, ⟨y, rfl⟩, rfl⟩
    · exact Or.inr ⟨φ y, ⟨y, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨y, rfl⟩, rfl⟩ | ⟨_, ⟨y, rfl⟩, rfl⟩)
    · exact ⟨_, doubleMap_ι₁ hφk y⟩
    · exact ⟨_, doubleMap_ι₂ hφk y⟩

/-- **It is an open embedding** when `φ`, `k`, `k'` are embeddings of structures. -/
theorem isOpenEmbedding_doubleMap (hk : B.IsIsoEmbedding A k) (hk' : B.IsIsoEmbedding A' k')
    (hσ : B.IsIsoEmbedding B σ) (hφ : A.IsIsoEmbedding A' φ) (hφk : ∀ w, φ (k w) = k' w) :
    IsOpenEmbedding (doubleMap (σ := σ) hφk) := by
  have o := hk.isOpenEmbedding
  have oσ := (isIsoEmbedding_comp hk hσ).isOpenEmbedding
  have o' := hk'.isOpenEmbedding
  have oσ' := (isIsoEmbedding_comp hk' hσ).isOpenEmbedding
  have oφ := hφ.isOpenEmbedding
  have e₁ := Causal.Gluing.isOpenEmbedding_ι₁ o' oσ'
  have e₂ := Causal.Gluing.isOpenEmbedding_ι₂ o' oσ'
  have cross : ∀ x y : Y, Causal.Gluing.ι₁ k' (k' ∘ σ) (φ x) = Causal.Gluing.ι₂ k' (k' ∘ σ) (φ y) →
      Causal.Gluing.ι₁ k (k ∘ σ) x = Causal.Gluing.ι₂ k (k ∘ σ) y := by
    intro x y h
    obtain ⟨w, hw, hw'⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff o'.injective oσ'.injective).1 h
    rw [← hφk] at hw
    have hw'' : φ (k (σ w)) = φ y := by rw [hφk]; exact hw'
    rw [← oφ.injective hw, ← oφ.injective hw'']
    exact ι₁_k w
  refine .of_continuous_injective_isOpenMap
    (Causal.Gluing.continuous_desc (e₁.continuous.comp oφ.continuous)
      (e₂.continuous.comp oφ.continuous)) ?_ ?_
  · intro a b hab
    rcases Causal.Gluing.exists_ι a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases Causal.Gluing.exists_ι b with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact congrArg _ (oφ.injective (e₁.injective hab))
    · exact cross x y hab
    · exact (cross y x hab.symm).symm
    · exact congrArg _ (oφ.injective (e₂.injective hab))
  · intro S hS
    have he : doubleMap (σ := σ) hφk '' S =
        (Causal.Gluing.ι₁ k' (k' ∘ σ) ∘ φ) '' (Causal.Gluing.ι₁ k (k ∘ σ) ⁻¹' S) ∪
          (Causal.Gluing.ι₂ k' (k' ∘ σ) ∘ φ) '' (Causal.Gluing.ι₂ k (k ∘ σ) ⁻¹' S) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases Causal.Gluing.exists_ι x with ⟨y, rfl⟩ | ⟨y, rfl⟩
        · exact Or.inl ⟨y, hx, rfl⟩
        · exact Or.inr ⟨y, hx, rfl⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨_, hy, rfl⟩
        · exact ⟨_, hy, rfl⟩
    rw [he]
    exact ((e₁.comp oφ).isOpenMap _ (hS.preimage Causal.Gluing.continuous_ι₁)).union
      ((e₂.comp oφ).isOpenMap _ (hS.preimage Causal.Gluing.continuous_ι₂))

/-- **The τ-double is functorial for embeddings of structures.** -/
theorem isIsoEmbedding_doubleMap [Nonempty Y] (hk : B.IsIsoEmbedding A k)
    (hk' : B.IsIsoEmbedding A' k') (hσ : B.IsIsoEmbedding B σ) (hφ : A.IsIsoEmbedding A' φ)
    (hφk : ∀ w, φ (k w) = k' w) :
    (double hk hσ).IsIsoEmbedding (double hk' hσ) (doubleMap (σ := σ) hφk) := by
  haveI : Nonempty Y' := ⟨φ (Classical.arbitrary Y)⟩
  haveI : Nonempty (Causal.Gluing k (k ∘ σ)) := ⟨Causal.Gluing.ι₁ _ _ (Classical.arbitrary Y)⟩
  have h₁ := isIsoEmbedding_ι₁ hk hσ
  have h₂ := isIsoEmbedding_ι₂ hk hσ
  have h₁' : A.IsIsoEmbedding (double hk' hσ)
      (doubleMap (σ := σ) hφk ∘ Causal.Gluing.ι₁ k (k ∘ σ)) := hφ.comp (isIsoEmbedding_ι₁ hk' hσ)
  have h₂' : A.IsIsoEmbedding (double hk' hσ)
      (doubleMap (σ := σ) hφk ∘ Causal.Gluing.ι₂ k (k ∘ σ)) := hφ.comp (isIsoEmbedding_ι₂ hk' hσ)
  refine SingularChartStructure.isIsoEmbedding_of_forall
    (isOpenEmbedding_doubleMap hk hk' hσ hφ hφk) (fun z => ?_) fun z hz b hb hzb e he hze => ?_
  · rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact (h₁'.mem_sing_iff y).trans (h₁.mem_sing_iff y).symm
    · exact (h₂'.mem_sing_iff y).trans (h₂.mem_sing_iff y).symm
  · rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact h₁.exists_smul_eq_of_comp h₁' hz hb hzb he hze
    · exact h₂.exists_smul_eq_of_comp h₂' hz hb hzb he hze

end Functor

/-! ## 2. The completed double -/

open PosposGlue PosposComplete PosposCausal PosposBoth TorusSwap

section Completed

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : CutChart C baseU)
  {ζ : ℝ} (hζ : 0 < ζ)

/-- The completed surgered surface of `GX.BBS.HSPosposComplete` at `u₀ = baseU`. -/
abbrev CSpace : Type := D.Space hζ hsTorusX_baseU

/-- Its structure. -/
abbrev CSurf : SingularHSStructure (CSpace D hζ) := D.completed hζ hsTorusX_baseU

/-- `D.ι₁ : M₁ → CSpace`, on the torus minus the closed leaf. -/
abbrev c₁ : M₁ hζ hsTorusX_baseU → CSpace D hζ :=
  Causal.Gluing.ι₁ (D.j₁ hζ hsTorusX_baseU) (D.j₂ hζ hsTorusX_baseU)

theorem isOpenEmbedding_c₁ : IsOpenEmbedding (c₁ D hζ) :=
  PosposIso.isOpenEmbedding_ι₁C D hζ hsTorusX_baseU

/-- A compact subset of `T` inside `M₁` is compact in the completed surface. -/
theorem isCompact_c₁_image {S : Set (Tor ζ)} (hS : IsCompact S)
    (hSM : S ⊆ (M₁ hζ hsTorusX_baseU : Set (Tor ζ))) :
    IsCompact (c₁ D hζ '' {m | (m : Tor ζ) ∈ S}) := by
  have h : IsCompact ((Subtype.val : M₁ hζ hsTorusX_baseU → Tor ζ) ⁻¹' S) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hSM)).2 hS
  exact h.image (isOpenEmbedding_c₁ D hζ).continuous

/-- `D.ι₁ '' τK`. -/
def KτC : Set (CSpace D hζ) := c₁ D hζ '' {m | (m : Tor ζ) ∈ Kτ ζ}

theorem isCompact_KτC : IsCompact (KτC D hζ) :=
  isCompact_c₁_image D hζ isCompact_Kτ (Kτ_subset_M₁ hζ)

/-- **`Y`**: the completed surface minus the closed leaf `τK`, open. -/
def Y : Opens (CSpace D hζ) :=
  ⟨(KτC D hζ)ᶜ, by
    haveI := D.t2Space hζ hsTorusX_baseU
    exact (isCompact_KτC D hζ).isClosed.isOpen_compl⟩

/-- The completed surface restricted to `Y`. -/
abbrev AY : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (Y D hζ) :=
  (CSurf D hζ).toChart.restrictOpens (Y D hζ)

/-- **`kY : M₀ → Y`**, `m ↦ D.ι₁ m`. -/
def kY (m : M₀ hζ) : Y D hζ :=
  ⟨c₁ D hζ ⟨m, M₀_le hζ m.2⟩, by
    rintro ⟨m', hm', he⟩
    have := (isOpenEmbedding_c₁ D hζ).injective he
    subst this
    exact m.2 (Or.inr hm')⟩

theorem nonempty_Y : Nonempty (Y D hζ) :=
  haveI := nonempty_M₀ hζ
  ⟨kY D hζ (Classical.arbitrary _)⟩

/-- **`kY` is an embedding of structures.** -/
theorem isIsoEmbedding_kY : (BT hζ).IsIsoEmbedding (AY D hζ) (kY D hζ) := by
  haveI := nonempty_M₀ hζ
  haveI := nonempty_Y D hζ
  haveI : Nonempty (M₁ (ζ := ζ) hζ hsTorusX_baseU) :=
    ⟨⟨_, M₀_le hζ (Classical.arbitrary (M₀ hζ)).2⟩⟩
  have h₁ : (BT hζ).IsIsoEmbedding (CSurf D hζ).toChart (c₁ D hζ ∘ opensIncl (M₀_le hζ)) :=
    (SingularChartStructure.isIsoEmbedding_opensIncl (hsTorusQuotient hζ).toChart
      (M₀_le hζ)).comp
      (SingularChartStructure.isIsoEmbedding_glue_ι₁ (D.isIsoEmbedding_j₁ hζ hsTorusX_baseU)
        (D.isIsoEmbedding_j₂ hζ hsTorusX_baseU))
  have hO : IsOpenEmbedding (Subtype.val : Y D hζ → CSpace D hζ) :=
    (Y D hζ).isOpen.isOpenEmbedding_subtypeVal
  exact SingularChartStructure.IsIsoEmbedding.of_comp
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (Y D hζ)) h₁
    ((IsOpenEmbedding.of_comp_iff (kY D hζ) hO).1 h₁.isOpenEmbedding)

/-- **The completed double `S̄₂`**: the τ-double of `Y`. -/
abbrev SbarSpace : Type := Causal.Gluing (kY D hζ) (kY D hζ ∘ σ hζ)

/-- **Its singular HS-structure.** -/
def Sbar : SingularHSStructure (SbarSpace D hζ) :=
  SingularHSStructure.ofChart (TauDouble.double (isIsoEmbedding_kY D hζ) (isIsoEmbedding_σ hζ))

/-- The first copy `Y → S̄₂`. -/
abbrev b₁ : Y D hζ → SbarSpace D hζ := Causal.Gluing.ι₁ (kY D hζ) (kY D hζ ∘ σ hζ)

/-- The second copy `Y → S̄₂`. -/
abbrev b₂ : Y D hζ → SbarSpace D hζ := Causal.Gluing.ι₂ (kY D hζ) (kY D hζ ∘ σ hζ)

/-- **The swap `T̄`** of the two copies. -/
abbrev Tbar : SbarSpace D hζ → SbarSpace D hζ := TauDouble.T (k := kY D hζ) (σ_σ hζ)

theorem injective_kY : Function.Injective (kY D hζ) :=
  (isIsoEmbedding_kY D hζ).isOpenEmbedding.injective

theorem injective_kYσ : Function.Injective (kY D hζ ∘ σ hζ) :=
  (TauDouble.isIsoEmbedding_comp (isIsoEmbedding_kY D hζ)
    (isIsoEmbedding_σ hζ)).isOpenEmbedding.injective

/-! ### Separation and compactness -/

include hζ in
/-- **An open `U ⊇ K` with `U ∩ τU = ∅`** (`K`, `τK` are disjoint compacts). -/
theorem exists_sepOpen : ∃ U : Set (Tor ζ), IsOpen U ∧ K ζ baseU ⊆ U ∧ Disjoint U (swap '' U) := by
  haveI := t2Space_hsTorusOrbits hζ
  obtain ⟨U₁, U₂, h₁, h₂, hK₁, hK₂, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_K (ζ := ζ) hsTorusX_baseU) isCompact_Kτ disjoint_K_Kτ
  refine ⟨U₁ ∩ swap ⁻¹' U₂, h₁.inter (h₂.preimage continuous_swap), fun m hm => ⟨hK₁ hm, hK₂ ?_⟩,
    Set.disjoint_left.2 ?_⟩
  · rw [← swap_image_K_baseU]; exact ⟨m, hm, rfl⟩
  · rintro _ ⟨hx, -⟩ ⟨y, ⟨-, hy⟩, rfl⟩
    exact Set.disjoint_left.1 hd hx hy

/-- A point of `Y` which is `D.ι₁ m` is `kY m`. -/
theorem exists_kY_eq (y : Y D hζ) {m : M₁ hζ hsTorusX_baseU} (h : c₁ D hζ m = y) :
    ∃ h₀ : (m : Tor ζ) ∈ M₀ hζ, kY D hζ ⟨m, h₀⟩ = y :=
  ⟨fun h' => h'.elim m.2 fun hτ => y.2 ⟨m, hτ, h⟩, Subtype.ext h⟩

/-- **The separation property of the completed double.** For `U` as in `exists_sepOpen`, `N` is the
complement of the compact `D.ι₁ {m ∉ U}`: it contains everything outside the glued part, and `w`,
`τ w` are never both in it. (The neighbourhood `D.N` of the closed meridian does not do.) -/
theorem separation_bar : ∃ N : Set (Y D hζ), IsOpen N ∧ (range (kY D hζ))ᶜ ⊆ N ∧
    ∀ w, kY D hζ w ∈ N → kY D hζ (σ hζ w) ∉ N := by
  haveI := t2Space_hsTorusOrbits hζ
  haveI := compactSpace_hsTorusOrbits hζ
  haveI := D.t2Space hζ hsTorusX_baseU
  obtain ⟨U, hU, hKU, hd⟩ := exists_sepOpen hζ
  have hcl : IsClosed (c₁ D hζ '' {m | (m : Tor ζ) ∈ Uᶜ}) :=
    (isCompact_c₁_image D hζ hU.isClosed_compl.isCompact
      fun m hm hK => hm (hKU hK)).isClosed
  have hmem : ∀ w : M₀ hζ, ((kY D hζ w : Y D hζ) : CSpace D hζ) ∉
      c₁ D hζ '' {m | (m : Tor ζ) ∈ Uᶜ} → (w : Tor ζ) ∈ U := fun w hw => by
    by_contra h
    exact hw ⟨⟨w, M₀_le hζ w.2⟩, h, rfl⟩
  refine ⟨Subtype.val ⁻¹' (c₁ D hζ '' {m | (m : Tor ζ) ∈ Uᶜ})ᶜ,
    hcl.isOpen_compl.preimage continuous_subtype_val, ?_, fun w h1 h2 => ?_⟩
  · rintro y hy ⟨m, -, hm⟩
    obtain ⟨h₀, h⟩ := exists_kY_eq D hζ y hm
    exact hy ⟨_, h⟩
  · exact Set.disjoint_left.1 hd (hmem w h1)
      ⟨swap (w : Tor ζ), hmem _ h2, swap_swap _⟩

/-- **(1) `S̄₂` is Hausdorff.** -/
theorem t2Space_Sbar : T2Space (SbarSpace D hζ) := by
  haveI := D.t2Space hζ hsTorusX_baseU
  obtain ⟨N, hN, hr, hs⟩ := separation_bar D hζ
  refine TauDouble.t2Space (isIsoEmbedding_kY D hζ) (isIsoEmbedding_σ hζ) (σ_σ hζ) hN ?_ hs
  rw [(isIsoEmbedding_kY D hζ).isOpenEmbedding.isOpen_range.frontier_eq]
  exact fun y hy => hr hy.2

/-- **(1) `S̄₂` is compact**: with `U` as in `exists_sepOpen` and `C₀` the complement of the open
`D.ι₁ (τU)` in the completed surface, `C₀` is compact, lies in `Y`, and its two copies cover. -/
theorem compactSpace_Sbar : CompactSpace (SbarSpace D hζ) := by
  haveI := D.compactSpace hζ hsTorusX_baseU
  obtain ⟨U, hU, hKU, hd⟩ := exists_sepOpen hζ
  have hτU : IsOpen (swap '' U) := (swapHomeo ζ).isOpenMap _ hU
  set C₀ : Set (CSpace D hζ) := (c₁ D hζ '' {m | (m : Tor ζ) ∈ swap '' U})ᶜ with hC₀
  have hC₀c : IsCompact C₀ :=
    (((isOpenEmbedding_c₁ D hζ).isOpenMap _
      (hτU.preimage continuous_subtype_val)).isClosed_compl).isCompact
  have hC₀Y : C₀ ⊆ (Y D hζ : Set (CSpace D hζ)) := by
    rintro x hx ⟨m, hm, rfl⟩
    refine hx ⟨m, ?_, rfl⟩
    have hm' : (m : Tor ζ) ∈ Kτ ζ := hm
    rw [← swap_image_K_baseU] at hm'
    exact image_mono hKU hm'
  have hC : IsCompact ((Subtype.val : Y D hζ → CSpace D hζ) ⁻¹' C₀) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by rw [Subtype.range_coe]; exact hC₀Y)).2 hC₀c
  -- a point of `Y` outside `C₀` is `kY m` with `kY (τ m) ∈ C₀`
  have key : ∀ y : Y D hζ, (y : CSpace D hζ) ∉ C₀ →
      ∃ m, kY D hζ m = y ∧ ((kY D hζ (σ hζ m) : Y D hζ) : CSpace D hζ) ∈ C₀ := by
    intro y hy
    obtain ⟨m, hm, hmy⟩ := not_not.1 hy
    obtain ⟨h₀, h⟩ := exists_kY_eq D hζ y hmy
    refine ⟨_, h, ?_⟩
    rintro ⟨m', hm', he⟩
    have he' : (m' : Tor ζ) = swap (m : Tor ζ) :=
      congrArg Subtype.val ((isOpenEmbedding_c₁ D hζ).injective he)
    obtain ⟨u, hu, hum⟩ := hm
    have hm'' : (m' : Tor ζ) ∈ swap '' U := hm'
    rw [he', ← hum, swap_swap] at hm''
    exact Set.disjoint_left.1 hd hu hm''
  refine ⟨?_⟩
  have hcov : (univ : Set (SbarSpace D hζ)) =
      b₁ D hζ '' (Subtype.val ⁻¹' C₀) ∪ b₂ D hζ '' (Subtype.val ⁻¹' C₀) := by
    refine (eq_univ_of_forall fun z => ?_).symm
    rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · by_cases hy : (y : CSpace D hζ) ∈ C₀
      · exact Or.inl ⟨y, hy, rfl⟩
      · obtain ⟨m, rfl, hm⟩ := key y hy
        exact Or.inr ⟨_, hm, (TauDouble.ι₁_k m).symm⟩
    · by_cases hy : (y : CSpace D hζ) ∈ C₀
      · exact Or.inr ⟨y, hy, rfl⟩
      · obtain ⟨m, rfl, hm⟩ := key y hy
        exact Or.inl ⟨_, hm, (TauDouble.swap_compat (σ_σ hζ) m).symm⟩
  rw [hcov]
  exact (hC.image Causal.Gluing.continuous_ι₁).union (hC.image Causal.Gluing.continuous_ι₂)

/-! ### The four apices -/

/-- `ι₁ m` is not a meridian point: `x̄` and `ȳ` are not on the torus part. -/
theorem c₁_ne_xBar (m : M₁ hζ hsTorusX_baseU) : c₁ D hζ m ≠ D.xBar hζ hsTorusX_baseU :=
  haveI := C.nonempty
  PosposIso.ι₁C_ne_ι₂C D hζ hsTorusX_baseU m (PosposIso.north_mem_meridian D)

theorem c₁_ne_yBar (m : M₁ hζ hsTorusX_baseU) : c₁ D hζ m ≠ D.yBar hζ hsTorusX_baseU :=
  haveI := C.nonempty
  PosposIso.ι₁C_ne_ι₂C D hζ hsTorusX_baseU m (PosposIso.south_mem_meridian D)

/-- `x̄` in `Y`. -/
def xY : Y D hζ := ⟨D.xBar hζ hsTorusX_baseU, fun ⟨m, _, h⟩ => c₁_ne_xBar D hζ m h⟩

/-- `ȳ` in `Y`. -/
def yY : Y D hζ := ⟨D.yBar hζ hsTorusX_baseU, fun ⟨m, _, h⟩ => c₁_ne_yBar D hζ m h⟩

/-- **The four apices**: `x̄`, `ȳ` of the first copy, `x̄`, `ȳ` of the second. -/
def x₁ : SbarSpace D hζ := b₁ D hζ (xY D hζ)

@[inherit_doc x₁] def y₁ : SbarSpace D hζ := b₁ D hζ (yY D hζ)

@[inherit_doc x₁] def x₂ : SbarSpace D hζ := b₂ D hζ (xY D hζ)

@[inherit_doc x₁] def y₂ : SbarSpace D hζ := b₂ D hζ (yY D hζ)

theorem xY_notMem_range : xY D hζ ∉ range (kY D hζ) := fun ⟨_, h⟩ =>
  c₁_ne_xBar D hζ _ (congrArg Subtype.val h)

theorem yY_notMem_range : yY D hζ ∉ range (kY D hζ) := fun ⟨_, h⟩ =>
  c₁_ne_yBar D hζ _ (congrArg Subtype.val h)

/-- A point of the first copy off the glued part is not in the second copy. -/
theorem b₁_ne_b₂ {a : Y D hζ} (ha : a ∉ range (kY D hζ)) (b : Y D hζ) :
    b₁ D hζ a ≠ b₂ D hζ b := fun h => by
  obtain ⟨w, hw, -⟩ :=
    (Causal.Gluing.ι₁_eq_ι₂_iff (injective_kY D hζ) (injective_kYσ D hζ)).1 h
  exact ha ⟨w, hw⟩

theorem xY_ne_yY : xY D hζ ≠ yY D hζ := fun h =>
  D.xBar_ne_yBar hζ hsTorusX_baseU (congrArg Subtype.val h)

/-- **(2) The four apices are distinct.** -/
theorem apices_distinct : x₁ D hζ ≠ y₁ D hζ ∧ x₁ D hζ ≠ x₂ D hζ ∧ x₁ D hζ ≠ y₂ D hζ ∧
    y₁ D hζ ≠ x₂ D hζ ∧ y₁ D hζ ≠ y₂ D hζ ∧ x₂ D hζ ≠ y₂ D hζ :=
  ⟨fun h => xY_ne_yY D hζ
      (Causal.Gluing.injective_ι₁ (injective_kY D hζ) (injective_kYσ D hζ) h),
    b₁_ne_b₂ D hζ (xY_notMem_range D hζ) _, b₁_ne_b₂ D hζ (xY_notMem_range D hζ) _,
    b₁_ne_b₂ D hζ (yY_notMem_range D hζ) _, b₁_ne_b₂ D hζ (yY_notMem_range D hζ) _,
    fun h => xY_ne_yY D hζ
      (Causal.Gluing.injective_ι₂ (injective_kY D hζ) (injective_kYσ D hζ) h)⟩

theorem AY_sing : (AY D hζ).sing = {xY D hζ, yY D hζ} := by
  have h : (AY D hζ).sing = Subtype.val ⁻¹' (CSurf D hζ).sing := rfl
  rw [h, D.completed_sing hζ hsTorusX_baseU]
  ext y
  exact or_congr (Subtype.ext_iff (a1 := y) (a2 := xY D hζ)).symm
    (Subtype.ext_iff (a1 := y) (a2 := yY D hζ)).symm

/-- **(2) The singular set of `S̄₂`** is the set of the four apices. -/
theorem Sbar_sing : (Sbar D hζ).sing = {x₁ D hζ, y₁ D hζ, x₂ D hζ, y₂ D hζ} := by
  have h : (Sbar D hζ).sing = b₁ D hζ '' (AY D hζ).sing ∪ b₂ D hζ '' (AY D hζ).sing := rfl
  rw [h, AY_sing, image_pair, image_pair, insert_union, singleton_union]
  rfl

/-- **(2) Exactly four singular points.** -/
theorem Sbar_sing_ncard : (Sbar D hζ).sing.ncard = 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := apices_distinct D hζ
  rw [Sbar_sing, ncard_insert_of_notMem (by simp [h1, h2, h3]),
    ncard_insert_of_notMem (by simp [h4, h5]), ncard_pair h6]

/-- An embedding of structures of `Y` into `S̄₂` gives an HS-isomorphism of an open set of `S̄₂`
onto an open set of the completed surface, inverse to it. -/
theorem exists_copyChart {b : Y D hζ → SbarSpace D hζ}
    (hb : (AY D hζ).IsIsoEmbedding (Sbar D hζ).toChart b) :
    ∃ ψ : OpenPartialHomeomorph (SbarSpace D hζ) (CSpace D hζ),
      (Sbar D hζ).IsIso (CSurf D hζ) ψ ∧ ∀ y, b y ∈ ψ.source ∧ ψ (b y) = y := by
  haveI := nonempty_Y D hζ
  obtain ⟨e, hes, rfl, heI⟩ := hb
  obtain ⟨v, hvs, hv, hvI⟩ :=
    SingularChartStructure.isIsoEmbedding_restrictOpens_val (CSurf D hζ).toChart (Y D hζ)
  have he : ∀ y, y ∈ e.source := fun y => by rw [hes]; trivial
  have heI' : (SingularHSStructure.ofChart (AY D hζ)).IsIso (Sbar D hζ) e := heI
  have hvI' : (SingularHSStructure.ofChart (AY D hζ)).IsIso (CSurf D hζ) v := hvI
  refine ⟨e.symm.trans v, heI'.symm.trans hvI', fun y => ⟨?_, ?_⟩⟩
  · rw [OpenPartialHomeomorph.trans_source, hvs, preimage_univ, inter_univ]
    exact e.map_source (he y)
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e.left_inv (he y), hv]

theorem isIsoEmbedding_b₁ : (AY D hζ).IsIsoEmbedding (Sbar D hζ).toChart (b₁ D hζ) :=
  haveI := nonempty_Y D hζ
  TauDouble.isIsoEmbedding_ι₁ (isIsoEmbedding_kY D hζ) (isIsoEmbedding_σ hζ)

theorem isIsoEmbedding_b₂ : (AY D hζ).IsIsoEmbedding (Sbar D hζ).toChart (b₂ D hζ) :=
  haveI := nonempty_Y D hζ
  TauDouble.isIsoEmbedding_ι₂ (isIsoEmbedding_kY D hζ) (isIsoEmbedding_σ hζ)

/-- Every point of `S̄₂` has an HS-isomorphism onto an open set of the completed surface. -/
theorem exists_copyChart_at (z : SbarSpace D hζ) :
    ∃ ψ : OpenPartialHomeomorph (SbarSpace D hζ) (CSpace D hζ),
      (Sbar D hζ).IsIso (CSurf D hζ) ψ ∧ z ∈ ψ.source := by
  rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · obtain ⟨ψ, h, h'⟩ := exists_copyChart D hζ (isIsoEmbedding_b₁ D hζ)
    exact ⟨ψ, h, (h' y).1⟩
  · obtain ⟨ψ, h, h'⟩ := exists_copyChart D hζ (isIsoEmbedding_b₂ D hζ)
    exact ⟨ψ, h, (h' y).1⟩

/-- An apex link of the completed surface at a point of `Y` is one of `S̄₂` at its image. -/
theorem isApexLink_of_copy {b : Y D hζ → SbarSpace D hζ}
    (hb : (AY D hζ).IsIsoEmbedding (Sbar D hζ).toChart b) (y : Y D hζ) {L' : Type}
    [TopologicalSpace L'] {C' : GammaLinkCircle L'} (h : (CSurf D hζ).IsApexLink y C') :
    (Sbar D hζ).IsApexLink (b y) C' := by
  obtain ⟨ψ, hI, hψ⟩ := exists_copyChart D hζ hb
  refine SingularHSStructure.IsApexLink.of_isIso hI (hψ y).1 ?_
  rw [(hψ y).2]
  exact h

/-- **(2) The links of the apices**: `C` at `x̄₁`, `x̄₂`, `C.antipode` at `ȳ₁`, `ȳ₂`. -/
theorem isApexLink_apices : (Sbar D hζ).IsApexLink (x₁ D hζ) C ∧
    (Sbar D hζ).IsApexLink (x₂ D hζ) C ∧ (Sbar D hζ).IsApexLink (y₁ D hζ) C.antipode ∧
    (Sbar D hζ).IsApexLink (y₂ D hζ) C.antipode :=
  ⟨isApexLink_of_copy D hζ (isIsoEmbedding_b₁ D hζ) _ (D.isApexLink_xBar hζ hsTorusX_baseU),
    isApexLink_of_copy D hζ (isIsoEmbedding_b₂ D hζ) _ (D.isApexLink_xBar hζ hsTorusX_baseU),
    isApexLink_of_copy D hζ (isIsoEmbedding_b₁ D hζ) _ (D.isApexLink_yBar hζ hsTorusX_baseU),
    isApexLink_of_copy D hζ (isIsoEmbedding_b₂ D hζ) _ (D.isApexLink_yBar hζ hsTorusX_baseU)⟩

/-- **(2) `S̄₂` is a singular HS-surface.** -/
theorem isSingularHSSurface_Sbar : IsSingularHSSurface (SbarSpace D hζ) (Sbar D hζ) := by
  haveI := t2Space_Sbar D hζ
  have hC := D.isSingularHSSurface hζ hsTorusX_baseU
  refine ⟨⟨inferInstance, fun z => ?_⟩, ?_, fun z hz => ?_⟩
  · obtain ⟨ψ, -, hz⟩ := exists_copyChart_at D hζ z
    obtain ⟨e, he⟩ := hC.1.exists_chart (ψ z)
    exact ⟨ψ.trans e, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hz, he⟩⟩
  · have hfin : (Sbar D hζ).sing.Finite := by rw [Sbar_sing]; exact Set.toFinite _
    haveI := hfin.to_subtype
    infer_instance
  · obtain ⟨ψ, hI, hzs⟩ := exists_copyChart_at D hζ z
    obtain ⟨L', _, C', Δ, φ, hφ, hφI⟩ := hC.2.2 (ψ z) ((hI.1 z hzs).2 hz)
    exact ⟨L', inferInstance, C', Δ, ψ.trans φ,
      by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hzs, hφ⟩, hI.trans hφI⟩

/-- **(2) No singularity of degree `≥ 4`** when `C` has degree `< 4`. -/
theorem noHighDegree_Sbar (h : ¬ C.linkType.IsHighDegree) :
    ∀ z ∈ (Sbar D hζ).sing, ¬ (Sbar D hζ).HasHighDegreeAt z := by
  have h' : ¬ C.antipode.linkType.IsHighDegree := by
    rw [GammaLinkCircle.linkType_antipode, LinkType.isHighDegree_iff, LinkType.degree_antipode,
      ← LinkType.isHighDegree_iff]
    exact h
  obtain ⟨hx1, hx2, hy1, hy2⟩ := isApexLink_apices D hζ
  intro z hz hh
  rw [Sbar_sing] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact h (hh.forall hx1)
  · exact h' (hh.forall hy1)
  · exact h (hh.forall hx2)
  · exact h' (hh.forall hy2)

/-! ### The swap -/

/-- **(3) The swap `T̄` is an HS-automorphism of `S̄₂`.** -/
theorem isIso_Tbar :
    (Sbar D hζ).IsIso (Sbar D hζ) (TauDouble.TIso (k := kY D hζ) (σ_σ hζ)) :=
  TauDouble.isIso_T (isIsoEmbedding_kY D hζ) (isIsoEmbedding_σ hζ) (σ_σ hζ)

/-- **(3) `T̄` exchanges the apices of the two copies.** -/
theorem Tbar_apices : Tbar D hζ (x₁ D hζ) = x₂ D hζ ∧ Tbar D hζ (x₂ D hζ) = x₁ D hζ ∧
    Tbar D hζ (y₁ D hζ) = y₂ D hζ ∧ Tbar D hζ (y₂ D hζ) = y₁ D hζ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **(1)–(3), assembled, for any cut chart `D` whose circle has degree `< 4`.** -/
theorem Sbar_spec (h : ¬ C.linkType.IsHighDegree) :
    CompactSpace (SbarSpace D hζ) ∧ T2Space (SbarSpace D hζ) ∧
      IsSingularHSSurface (SbarSpace D hζ) (Sbar D hζ) ∧
      (Sbar D hζ).sing = {x₁ D hζ, y₁ D hζ, x₂ D hζ, y₂ D hζ} ∧
      (Sbar D hζ).sing.ncard = 4 ∧
      ((Sbar D hζ).IsApexLink (x₁ D hζ) C ∧ (Sbar D hζ).IsApexLink (x₂ D hζ) C ∧
        (Sbar D hζ).IsApexLink (y₁ D hζ) C.antipode ∧
        (Sbar D hζ).IsApexLink (y₂ D hζ) C.antipode) ∧
      (∀ z ∈ (Sbar D hζ).sing, ¬ (Sbar D hζ).HasHighDegreeAt z) ∧
      (Sbar D hζ).IsIso (Sbar D hζ) (TauDouble.TIso (k := kY D hζ) (σ_σ hζ)) ∧
      (TauDouble.TIso (k := kY D hζ) (σ_σ hζ)).source = univ ∧
      (∀ z, Tbar D hζ (Tbar D hζ z) = z) ∧
      (Tbar D hζ (x₁ D hζ) = x₂ D hζ ∧ Tbar D hζ (x₂ D hζ) = x₁ D hζ ∧
        Tbar D hζ (y₁ D hζ) = y₂ D hζ ∧ Tbar D hζ (y₂ D hζ) = y₁ D hζ) :=
  ⟨compactSpace_Sbar D hζ, t2Space_Sbar D hζ, isSingularHSSurface_Sbar D hζ, Sbar_sing D hζ,
    Sbar_sing_ncard D hζ, isApexLink_apices D hζ, noHighDegree_Sbar D hζ h, isIso_Tbar D hζ,
    TauDouble.TIso_source _, TauDouble.T_T _, Tbar_apices D hζ⟩

/-! ## 3. `S₂` is `S̄₂` minus its four apices -/

section Iso

variable (l : ℝ) (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ))

/-- **The hypotheses on `Φ`**: those that `GX.PosposIso.pospos_complete_iso` provides for `λ ≠ 0`:
an HS-isomorphism of DEC-296's surgered surface onto the completed surface minus `{x̄, ȳ}`, the
identity on `M₁`. -/
structure IsCopyIso : Prop where
  source_eq : Φ.source = univ
  target_eq : Φ.target = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}ᶜ
  isIso : (Surf hζ l).IsIso (CSurf D hζ) Φ
  map_i₁ : ∀ m, Φ (i₁ hζ l m) = c₁ D hζ m

variable {D hζ l Φ} (H : IsCopyIso D hζ l Φ)
include H

theorem IsCopyIso.injective : Function.Injective Φ := fun a b h =>
  Φ.injOn (by rw [H.source_eq]; trivial) (by rw [H.source_eq]; trivial) h

/-- `Φ` maps `O` into `Y`. -/
theorem IsCopyIso.mem_Y (q : O hζ l) : Φ q ∈ Y D hζ := by
  rintro ⟨m, hm, he⟩
  rw [← H.map_i₁] at he
  exact q.2 ⟨m, hm, H.injective he⟩

/-- `Φ : O → Y`. -/
def IsCopyIso.φ (q : O hζ l) : Y D hζ := ⟨Φ q, H.mem_Y q⟩

theorem IsCopyIso.φ_k (m : M₀ hζ) : H.φ (k hζ l m) = kY D hζ m :=
  Subtype.ext (H.map_i₁ _)

theorem IsCopyIso.isIsoEmbedding_φ : (AO hζ l).IsIsoEmbedding (AY D hζ) H.φ := by
  haveI := PosposBothComplete.nonempty_Y D hζ
  haveI := nonempty_M₀ hζ
  haveI : Nonempty (O hζ l) := ⟨k hζ l (Classical.arbitrary _)⟩
  have hΦ : (Surf hζ l).toChart.IsIsoEmbedding (CSurf D hζ).toChart Φ :=
    ⟨Φ, H.source_eq, rfl, H.isIso⟩
  have h₁ : (AO hζ l).IsIsoEmbedding (CSurf D hζ).toChart (Subtype.val ∘ H.φ) :=
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (O hζ l)).comp hΦ
  exact SingularChartStructure.IsIsoEmbedding.of_comp
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (Y D hζ)) h₁
    ((IsOpenEmbedding.of_comp_iff H.φ (Y D hζ).isOpen.isOpenEmbedding_subtypeVal).1
      h₁.isOpenEmbedding)

/-- The range of `Φ : O → Y` is `Y` minus its two apices. -/
theorem IsCopyIso.range_φ : range H.φ = {xY D hζ, yY D hζ}ᶜ := by
  ext y
  have hy : y ∈ ({xY D hζ, yY D hζ}ᶜ : Set (Y D hζ)) ↔ (y : CSpace D hζ) ∈ Φ.target := by
    rw [H.target_eq]
    exact not_congr (or_congr (Subtype.ext_iff (a1 := y) (a2 := xY D hζ))
      (Subtype.ext_iff (a1 := y) (a2 := yY D hζ)))
  rw [hy]
  constructor
  · rintro ⟨q, rfl⟩
    exact Φ.map_source (by rw [H.source_eq]; trivial)
  · intro ht
    refine ⟨⟨Φ.symm y, ?_⟩, Subtype.ext (Φ.right_inv ht)⟩
    rintro ⟨m, hm, he⟩
    refine y.2 ⟨m, hm, ?_⟩
    rw [← H.map_i₁, he, Φ.right_inv ht]

/-- **The map `Ψ : S₂ → S̄₂`**: `Φ` on each copy (`Causal.Gluing.desc`). -/
def IsCopyIso.Ψ : S₂Space hζ l → SbarSpace D hζ := doubleMap (σ := σ hζ) H.φ_k

/-- **Its range is `S̄₂` minus its singular set.** -/
theorem IsCopyIso.range_Ψ : range H.Ψ = (Sbar D hζ).singᶜ := by
  have h : (Sbar D hζ).sing = b₁ D hζ '' (AY D hζ).sing ∪ b₂ D hζ '' (AY D hζ).sing := rfl
  rw [IsCopyIso.Ψ, range_doubleMap, H.range_φ, ← AY_sing]
  ext z
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) hz
    · exact hy (((isIsoEmbedding_b₁ D hζ).mem_sing_iff y).1 hz)
    · exact hy (((isIsoEmbedding_b₂ D hζ).mem_sing_iff y).1 hz)
  · intro hz
    rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨y, fun hy => hz (((isIsoEmbedding_b₁ D hζ).mem_sing_iff y).2 hy), rfl⟩
    · exact Or.inr ⟨y, fun hy => hz (((isIsoEmbedding_b₂ D hζ).mem_sing_iff y).2 hy), rfl⟩

/-- **(4) `S₂ ≅ S̄₂ ∖ {x̄₁, ȳ₁, x̄₂, ȳ₂}`**, for `Φ` as in `IsCopyIso`: an HS-isomorphism with source
`univ` and target the complement of the singular set, `Φ` on each copy, commuting with the two swaps,
the identity on the torus part. -/
theorem IsCopyIso.exists_iso :
    ∃ Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ),
      Ψ.source = univ ∧ Ψ.target = (Sbar D hζ).singᶜ ∧ (S₂ hζ l).IsIso (Sbar D hζ) Ψ ∧
      (∀ z, Ψ (Tsym hζ l z) = Tbar D hζ (Ψ z)) ∧
      (∀ q : O hζ l, ∃ h : Φ q ∈ Y D hζ, Ψ (ι₁ hζ l q) = b₁ D hζ ⟨Φ q, h⟩ ∧
        Ψ (ι₂ hζ l q) = b₂ D hζ ⟨Φ q, h⟩) ∧
      ∀ m : M₀ hζ, Ψ (ι₁ hζ l (k hζ l m)) = b₁ D hζ (kY D hζ m) := by
  haveI := nonempty_M₀ hζ
  haveI : Nonempty (O hζ l) := ⟨k hζ l (Classical.arbitrary _)⟩
  have hE : (S₂ hζ l).toChart.IsIsoEmbedding (Sbar D hζ).toChart H.Ψ :=
    isIsoEmbedding_doubleMap (isIsoEmbedding_k hζ l) (isIsoEmbedding_kY D hζ)
      (isIsoEmbedding_σ hζ) H.isIsoEmbedding_φ H.φ_k
  obtain ⟨Ψ, hs, hΨ, hI⟩ := hE
  refine ⟨Ψ, hs, ?_, hI, fun z => ?_, fun q => ⟨H.mem_Y q, ?_, ?_⟩, fun m => ?_⟩
  · rw [← H.range_Ψ, ← hΨ, ← image_univ, ← hs, Ψ.image_source_eq_target]
  · rw [hΨ]; exact doubleMap_T H.φ_k (σ_σ hζ) z
  · rw [hΨ]; rfl
  · rw [hΨ]; rfl
  · rw [hΨ, ← H.φ_k]; rfl

end Iso

end Completed

/-! ## 4. The pospos surgery in both components, completed -/

section Pospos

open PosposLink

/-- **(1)–(4) The surface of record of DEC-297 completed at its four apices**, for every `ζ > 0` and
`λ ≠ 0`: with `GX.PosposIso.pospos_complete_iso`'s link `L = ℝ/⟨δ² g⟩` at `x = −u₀` of `P_λ` (`C`
below) and its cut chart `D`, the completed double `S̄₂` is a compact Hausdorff singular HS-surface
with exactly four singular points `x̄₁, ȳ₁, x̄₂, ȳ₂`, linked by `C` at `x̄₁, x̄₂` and by `C.antipode` at
`ȳ₁, ȳ₂`, none of degree `≥ 4`; `C` has type `.lightlike false true 2` iff `λ < 0` and
`.lightlike false false 2` iff `0 < λ`; the swap `T̄` is an involutive HS-automorphism exchanging the
apices of the two copies; and `S₂ hζ λ` is HS-isomorphic to `S̄₂` minus the four apices, by a map
commuting with the swaps, which is on each copy an HS-isomorphism `Φ` of the surgered surface onto the
completed surface minus `{x̄, ȳ}`, and the identity on the torus part. -/
theorem pospos_both_complete {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl0 : l ≠ 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (θ : TpHS xPt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (Dv : ℝ → ℝ) (g : GTilde), IsOrientedTangent xPt θ ∧
      (∀ t, linkCover xPt θ (g t) = gammaPar l • linkCover xPt θ t) ∧ (∃ y, g y = y) ∧
      (GammaLinkCircle.mk xPt cs hcs hL).IsLiftedDev θ E Dv (GTilde.delta ^ (2 : ℤ) * g) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false true 2) ↔ l < 0) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).HasType (.lightlike false false 2) ↔ 0 < l) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).antipode.HasType (.lightlike true true 2) ↔ l < 0) ∧
      ((GammaLinkCircle.mk xPt cs hcs hL).antipode.HasType (.lightlike true false 2) ↔ 0 < l) ∧
      ∃ D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU,
        CompactSpace (SbarSpace D hζ) ∧ T2Space (SbarSpace D hζ) ∧
        IsSingularHSSurface (SbarSpace D hζ) (Sbar D hζ) ∧
        (Sbar D hζ).sing = {x₁ D hζ, y₁ D hζ, x₂ D hζ, y₂ D hζ} ∧
        (Sbar D hζ).sing.ncard = 4 ∧
        ((Sbar D hζ).IsApexLink (x₁ D hζ) (GammaLinkCircle.mk xPt cs hcs hL) ∧
          (Sbar D hζ).IsApexLink (x₂ D hζ) (GammaLinkCircle.mk xPt cs hcs hL) ∧
          (Sbar D hζ).IsApexLink (y₁ D hζ) (GammaLinkCircle.mk xPt cs hcs hL).antipode ∧
          (Sbar D hζ).IsApexLink (y₂ D hζ) (GammaLinkCircle.mk xPt cs hcs hL).antipode) ∧
        (∀ z ∈ (Sbar D hζ).sing, ¬ (Sbar D hζ).HasHighDegreeAt z) ∧
        (Sbar D hζ).IsIso (Sbar D hζ) (TauDouble.TIso (k := kY D hζ) (σ_σ hζ)) ∧
        (∀ z, Tbar D hζ (Tbar D hζ z) = z) ∧
        (Tbar D hζ (x₁ D hζ) = x₂ D hζ ∧ Tbar D hζ (x₂ D hζ) = x₁ D hζ ∧
          Tbar D hζ (y₁ D hζ) = y₂ D hζ ∧ Tbar D hζ (y₂ D hζ) = y₁ D hζ) ∧
        ∃ (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ))
          (Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)), IsCopyIso D hζ l Φ ∧
          Ψ.source = univ ∧ Ψ.target = (Sbar D hζ).singᶜ ∧ (S₂ hζ l).IsIso (Sbar D hζ) Ψ ∧
          (∀ z, Ψ (Tsym hζ l z) = Tbar D hζ (Ψ z)) ∧
          (∀ q : O hζ l, ∃ h : Φ q ∈ Y D hζ, Ψ (ι₁ hζ l q) = b₁ D hζ ⟨Φ q, h⟩ ∧
            Ψ (ι₂ hζ l q) = b₂ D hζ ⟨Φ q, h⟩) ∧
          ∀ m : M₀ hζ, Ψ (ι₁ hζ l (k hζ l m)) = b₁ D hζ (kY D hζ m) := by
  obtain ⟨L, _, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h, h1, h2, D, -, -, -, Φ, hs, ht, hI, hi,
    -⟩ := PosposIso.pospos_complete_iso hζ hl0
  obtain ⟨-, -, h3, h4, -⟩ := pospos_link hl0 hθ hg hfix h
  have hdeg : ¬ (GammaLinkCircle.mk xPt cs hcs hL).linkType.IsHighDegree := by
    rcases lt_or_gt_of_ne hl0 with hl | hl
    · exact lowDegree_of_lightlike_two (h1.2 hl)
    · exact lowDegree_of_lightlike_two (h2.2 hl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, a10, a11⟩ := Sbar_spec D hζ hdeg
  have H := IsCopyIso.mk hs ht hI hi
  obtain ⟨Ψ, b1, b2, b3, b4, b5, b6⟩ := H.exists_iso
  exact ⟨L, inferInstance, cs, hcs, hL, θ, E, Dv, g, hθ, hg, hfix, h, h1, h2, h3, h4, D, a1, a2,
    a3, a4, a5, a6, a7, a8, a10, a11, Φ, Ψ, H, b1, b2, b3, b4, b5, b6⟩

/-- **Instance** (`ζ = 1`, at `λ = −1` and at `λ = 1`, without naming either the printed « negative
way »): `S̄₂` is compact, a singular HS-surface, with exactly four singular points, the pairwise
distinct `x̄₁, ȳ₁, x̄₂, ȳ₂`, of light-like type of degree `2` (`.lightlike false true 2` at `x̄₁, x̄₂` for
`λ = −1`, `.lightlike false false 2` for `λ = 1`, and `true` first at `ȳ₁, ȳ₂`), and `S₂` is
HS-isomorphic to `S̄₂` minus them, compatibly with the swaps. -/
theorem both_complete_one_instance :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU),
      C.pt = xPt ∧ C.HasType (.lightlike false true 2) ∧
      C.antipode.HasType (.lightlike true true 2) ∧
      CompactSpace (SbarSpace D one_pos) ∧
      IsSingularHSSurface (SbarSpace D one_pos) (Sbar D one_pos) ∧
      (Sbar D one_pos).sing = {x₁ D one_pos, y₁ D one_pos, x₂ D one_pos, y₂ D one_pos} ∧
      (Sbar D one_pos).sing.ncard = 4 ∧
      (x₁ D one_pos ≠ y₁ D one_pos ∧ x₁ D one_pos ≠ x₂ D one_pos ∧ x₁ D one_pos ≠ y₂ D one_pos ∧
        y₁ D one_pos ≠ x₂ D one_pos ∧ y₁ D one_pos ≠ y₂ D one_pos ∧ x₂ D one_pos ≠ y₂ D one_pos) ∧
      ((Sbar D one_pos).IsApexLink (x₁ D one_pos) C ∧ (Sbar D one_pos).IsApexLink (x₂ D one_pos) C ∧
        (Sbar D one_pos).IsApexLink (y₁ D one_pos) C.antipode ∧
        (Sbar D one_pos).IsApexLink (y₂ D one_pos) C.antipode) ∧
      ∃ Ψ : OpenPartialHomeomorph (S₂Space one_pos (-1)) (SbarSpace D one_pos),
        Ψ.source = univ ∧ Ψ.target = {x₁ D one_pos, y₁ D one_pos, x₂ D one_pos, y₂ D one_pos}ᶜ ∧
        (S₂ one_pos (-1)).IsIso (Sbar D one_pos) Ψ ∧
        ∀ z, Ψ (Tsym one_pos (-1) z) = Tbar D one_pos (Ψ z)) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU),
      C.pt = xPt ∧ C.HasType (.lightlike false false 2) ∧
      C.antipode.HasType (.lightlike true false 2) ∧
      CompactSpace (SbarSpace D one_pos) ∧
      IsSingularHSSurface (SbarSpace D one_pos) (Sbar D one_pos) ∧
      (Sbar D one_pos).sing = {x₁ D one_pos, y₁ D one_pos, x₂ D one_pos, y₂ D one_pos} ∧
      (Sbar D one_pos).sing.ncard = 4 ∧
      (x₁ D one_pos ≠ y₁ D one_pos ∧ x₁ D one_pos ≠ x₂ D one_pos ∧ x₁ D one_pos ≠ y₂ D one_pos ∧
        y₁ D one_pos ≠ x₂ D one_pos ∧ y₁ D one_pos ≠ y₂ D one_pos ∧ x₂ D one_pos ≠ y₂ D one_pos) ∧
      ((Sbar D one_pos).IsApexLink (x₁ D one_pos) C ∧ (Sbar D one_pos).IsApexLink (x₂ D one_pos) C ∧
        (Sbar D one_pos).IsApexLink (y₁ D one_pos) C.antipode ∧
        (Sbar D one_pos).IsApexLink (y₂ D one_pos) C.antipode) ∧
      ∃ Ψ : OpenPartialHomeomorph (S₂Space one_pos 1) (SbarSpace D one_pos),
        Ψ.source = univ ∧ Ψ.target = {x₁ D one_pos, y₁ D one_pos, x₂ D one_pos, y₂ D one_pos}ᶜ ∧
        (S₂ one_pos 1).IsIso (Sbar D one_pos) Ψ ∧
        ∀ z, Ψ (Tsym one_pos 1 z) = Tbar D one_pos (Ψ z)) := by
  constructor
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, h1, -, h3, -, D, a1, -, a3, a4, a5, a6, -, -,
      -, -, -, Ψ, -, b1, b2, b3, b4, -⟩ := pospos_both_complete one_pos (by norm_num : (-1 : ℝ) ≠ 0)
    exact ⟨L, inferInstance, _, D, rfl, h1.2 (by norm_num), h3.2 (by norm_num), a1, a3, a4, a5,
      apices_distinct D one_pos, a6, Ψ, b1, by rw [b2, a4], b3, b4⟩
  · obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, -, h2, -, h4, D, a1, -, a3, a4, a5, a6, -, -,
      -, -, -, Ψ, -, b1, b2, b3, b4, -⟩ := pospos_both_complete one_pos (by norm_num : (1 : ℝ) ≠ 0)
    exact ⟨L, inferInstance, _, D, rfl, h2.2 (by norm_num), h4.2 (by norm_num), a1, a3, a4, a5,
      apices_distinct D one_pos, a6, Ψ, b1, by rw [b2, a4], b3, b4⟩

end Pospos

end PosposBothComplete

end GX
