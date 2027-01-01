import GX.BBS.HSTorusSwap
import GX.BBS.HSPosposSurvival

/-!
# The pospos surgery in both de Sitter components: the τ-double of DEC-296's surgered surface, its symmetry and its two surgered regions

Research target `T-bbs-pospos-both` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N60 § 1,
N59 §§ 3, 6), on the surface of record of DEC-297 for the necessity claim of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171). **No label is marked**: `bbsrem:pospos`
also claims the causality of the surgered surface, the closed leaves of the positive surgery and that
every leaf of `𝓕₂` joins the two boundary components, none of which this file proves; this file
builds DEC-297's surface, its symmetry and its two surgered regions. 0 `sorry`, standard axioms only.

> In Proposition~\ref{pro.hyphyp} the positivity hypothesis is necessary. Indeed, consider a regular
> HS-surface made of one annular past hyperbolic region connected to one annular future hyperbolic
> region by two de Sitter regions isometric to the region $T' = W/\langle\gamma_{0}\rangle$ appearing
> in the proof of Proposition~\ref{pro.hyphyp}. [...] Cut along $L$, and glue back by a parabolic
> isometry fixing $x$ and $y$. (l.2162–2167)

DEC-297 (delegated): « the surface of record is the regular HS-torus hsTorusQuotient with DEC-296's
parabolic surgery made in each of its two de Sitter components, the second being the image of the
first under the involution τ of the torus induced by the rotation by π of the space plane
(GX.TorusSwap.swap_spec), so with the parabolic τ P_λ τ⁻¹. »

## Main declarations

* **The τ-double, for any space** (namespace `GX.TauDouble`, the recommended generic form): for an
  embedding of structures `k : W → Y` and an involution `σ` of `W` which is an embedding of
  structures, `GX.TauDouble.double` is `SingularChartStructure.glue` on `Causal.Gluing k (k ∘ σ)`;
  regular when `Y` is (`…double_sing_eq_empty`); **Hausdorff** when `Y` is and an open
  `N ⊇ frontier (range k)` never contains both `k w` and `k (σ w)` (`…t2Space`); its symmetry
  `GX.TauDouble.T = Causal.Gluing.desc ι₂ ι₁` is an involution (`…T_T`), with `T ∘ ι₁ = ι₂`, equal
  to `σ` on the glued part (`…T_ι₁_k`), and an **automorphism** with source `univ` (`…isIso_T`);
  `ι₁ ∘ k` is an embedding of structures (`…isIsoEmbedding_ι₁_k`); all of it in
  `GX.TauDouble.double_spec`.
* **(1) The data** (namespace `GX.PosposBoth`, `u₀ = baseU`, `P = PosposGlue.parab λ`):
  `Kτ = τ K = K ζ (R_π u₀)` (`…swap_image_K_baseU`), compact (`…isCompact_Kτ`), over `X < 0`
  while `K` is over `X > 0` (`…overNeg_of_mem_Kτ`, `…overPos_of_mem_K`), so inside `M₁`
  (`…Kτ_subset_M₁`); `M₀ = (K ∪ τK)ᶜ` open with `τ M₀ = M₀` (`…swap_image_M₀`);
  `O = Sp ∖ i₁ '' τK` open (`GX.PosposBoth.O`), containing `D′` (`…region_subset_O`);
  `GX.PosposBoth.data_spec`.
* **(2) The embeddings** `k = i₁ ∘ incl : M₀ → O` and `k ∘ σ` (`σ = τ` on `M₀`) of the torus
  restricted to `M₀` into `Surf` restricted to `O` (`…isIsoEmbedding_k`, `…isIsoEmbedding_σ`).
* **(3) `S₂`** (`GX.PosposBoth.S₂` on `GX.PosposBoth.S₂Space = Causal.Gluing k (k ∘ σ)`, read
  back by `ofChart`): **regular** (`…S₂_sing`) and **Hausdorff** (`…t2Space_S₂`, through
  `…separation`: the complement of `i₁ '' M₀` in `O` is the cut leaf `i₂ '' ℓ`
  (`…compl_range_k`), and `w`, `τ w` are never both in the strip `i₂ '' V`: both would be over
  `X > 0`, against `X ∘ R_π = −X`).
* **(4) The symmetry** `GX.PosposBoth.Tsym`: an HS-automorphism of `S₂` with source `univ`
  (`…isIso_Tsym`), an involution, `T ∘ ι₁ = ι₂`, and `τ` on the torus part.
* **(5) Faithfulness to DEC-297** (`GX.PosposBoth.faithful_spec`): `S₂` is the disjoint union of the
  torus part `ι₁ '' (i₁ '' M₀)`, HS-isomorphic to the torus minus `K ∪ τK` through `ι₁ ∘ k`
  (`…isIsoEmbedding_torusPart`), of the cut leaf of the first copy and of the cut leaf of the second
  copy, its image by `T` (`…decomposition`, `…Tsym_image_cutLeaf`); the first strip is glued by
  `P_λ` (`…strip_one`), the second is `R_π V`, glued by `R_π P_λ R_π⁻¹` (`…strip_two`).
* **(6) The two surgered regions** `D′_I = ι₁ '' D′` (`GX.PosposBoth.DI`) and
  `D′_J = ι₂ '' D′ = T '' D′_I` (`GX.PosposBoth.DJ`, `…Tsym_image_DI`): open, disjoint
  (`…disjoint_DI_DJ`), not empty, and every point that a chart of `S₂` sends into `dS²` lies in
  `D′_I ∪ D′_J` (`…cover_DI_DJ`: a point of `regionMinus ∩ O` is identified by the gluing with a
  point of `ι₂ '' D′`).
* **Headline** `GX.PosposBoth.both_spec` ((2)–(4), (6), every `ζ > 0`, every `λ`);
  **instance** `GX.PosposBoth.both_one_instance` (`ζ = 1`, at `λ = −1` and at `λ = 1`).

## Hypothesis checklist

| roadmap (T-bbs-pospos-both) / DEC-297 | here |
|---|---|
| the regular HS-torus `hsTorusQuotient`, DEC-296's surgery at `u₀ = baseU`, `P = parab λ` | ✓ `PosposCausal.Sp`, `Surf` |
| the second surgery the `τ`-image of the first, parabolic `τ P_λ τ⁻¹` | ✓ the second copy of `O`, glued to the first by `τ` on the torus part; its strip is `R_π V` glued by `R_π P_λ R_π⁻¹` (`strip_two`) |
| « regular » | ✓ `S₂_sing` |
| Hausdorff (a surface) | ✓ `t2Space_S₂` |
| `T` an HS-automorphism, `T ∘ T = id`, `T ∘ ι₁ = ι₂`, `τ` on the torus part | ✓ `isIso_Tsym`, `both_spec` |
| `D′_I`, `D′_J = T '' D′_I` open, disjoint, covering the de Sitter part | ✓ `isOpen_DI`, `isOpen_DJ`, `disjoint_DI_DJ`, `Tsym_image_DI`, `cover_DI_DJ` |
| the sign of the « negative way » (l.2169) | every statement holds for every `λ`; it is `λ < 0` (DEC-388 (h)) |
| generic form for any `Y` (recommended) | ✓ `TauDouble.double_spec`, hypotheses an embedding of structures `k`, an involution `σ` which is one, the separation property; instance: `PosposBoth.isIsoEmbedding_k`, `PosposBoth.isIsoEmbedding_σ`, `PosposBoth.σ_σ`, `PosposBoth.separation` |

## SCOPE (disclosed)

* **(a) A definitional choice, not a reading.** DEC-297 fixes the surface; its presentation as the
  τ-double is chosen here (N60 § 1) and clause (5) (`faithful_spec`, `strip_one`, `strip_two`)
  proves that it is that surface: the torus minus `K ∪ τK`, plus the cut leaf in `D_I` glued by
  `P_λ` and the cut leaf in `D_J` glued by `R_π P_λ R_π⁻¹`.
* **(b) Not here.** The causality of `S₂` (T-bbs-pospos-both-causal), its completion at the four
  apices (T-bbs-pospos-both-complete), the topology of the regions (that `D′_I` is connected, an
  annulus, an element of `dsRegions`: T-bbs-pospos-both-regions), « every leaf of `𝓕₂` joins the two
  boundary components », and the necessity claim of `bbsprop:hyphyp` itself.
* **(c) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsOpenEmbedding.of_comp_iff`, `Subtype.isCompact_iff`; builds on the strict `GX.BBS.HSTorusSwap`
(`swap`, `swapT`, `isIso_swapIso`, `swap_image_K`), `GX.BBS.HSPosposSurvival` and through them
`GX.BBS.HSPosposCausal` (`region`, `regionMinus`, `cover_region`, `chart_rel_torus`),
`GX.BBS.HSPosposGlue`, `GX.BBS.KStructureGlue` (`glue`, `t2Space_gluing_iff`),
`GX.BBS.KStructureFamilyGlue` (`IsIsoEmbedding.comp`, `.of_comp`, `.exists_smul_eq_of_comp`);
lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

namespace TauDouble

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]
variable {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y]
  {B : SingularChartStructure G X W} {A : SingularChartStructure G X Y} {k : W → Y} {σ : W → W}

/-- `k ∘ σ` is an embedding of structures. -/
theorem isIsoEmbedding_comp (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ) :
    B.IsIsoEmbedding A (k ∘ σ) :=
  hσ.comp hk

/-- **The τ-double**: `Y ⊔ Y` modulo `k w ∼ k (σ w)` (first copy, second copy). -/
def double (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ) :
    SingularChartStructure G X (Causal.Gluing k (k ∘ σ)) :=
  SingularChartStructure.glue hk (isIsoEmbedding_comp hk hσ)

omit [TopologicalSpace W] [TopologicalSpace Y] in
theorem ι₁_k (w : W) :
    Causal.Gluing.ι₁ k (k ∘ σ) (k w) = Causal.Gluing.ι₂ k (k ∘ σ) (k (σ w)) :=
  Causal.Gluing.ι₁_j₁ w

omit [TopologicalSpace W] [TopologicalSpace Y] in
/-- The compatibility of the swap of the two copies. -/
theorem swap_compat (hσσ : ∀ w, σ (σ w) = w) (w : W) :
    Causal.Gluing.ι₂ k (k ∘ σ) (k w) = Causal.Gluing.ι₁ k (k ∘ σ) (k (σ w)) := by
  rw [ι₁_k, hσσ]

/-- **The symmetry `T` of the τ-double**: the swap of the two copies. -/
def T (hσσ : ∀ w, σ (σ w) = w) : Causal.Gluing k (k ∘ σ) → Causal.Gluing k (k ∘ σ) :=
  Causal.Gluing.desc (Causal.Gluing.ι₂ k (k ∘ σ)) (Causal.Gluing.ι₁ k (k ∘ σ)) (swap_compat hσσ)

omit [TopologicalSpace W] [TopologicalSpace Y] in
@[simp] theorem T_ι₁ (hσσ : ∀ w, σ (σ w) = w) (y : Y) :
    T hσσ (Causal.Gluing.ι₁ k (k ∘ σ) y) = Causal.Gluing.ι₂ k (k ∘ σ) y := rfl

omit [TopologicalSpace W] [TopologicalSpace Y] in
@[simp] theorem T_ι₂ (hσσ : ∀ w, σ (σ w) = w) (y : Y) :
    T hσσ (Causal.Gluing.ι₂ k (k ∘ σ) y) = Causal.Gluing.ι₁ k (k ∘ σ) y := rfl

omit [TopologicalSpace W] [TopologicalSpace Y] in
theorem T_T (hσσ : ∀ w, σ (σ w) = w) (z : Causal.Gluing k (k ∘ σ)) : T hσσ (T hσσ z) = z := by
  rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;> rfl

omit [TopologicalSpace W] [TopologicalSpace Y] in
/-- **On the glued part `T` is `σ`**: `T (ι₁ (k w)) = ι₁ (k (σ w))`. -/
theorem T_ι₁_k (hσσ : ∀ w, σ (σ w) = w) (w : W) :
    T hσσ (Causal.Gluing.ι₁ k (k ∘ σ) (k w)) = Causal.Gluing.ι₁ k (k ∘ σ) (k (σ w)) :=
  swap_compat hσσ w

omit [TopologicalSpace W] in
theorem continuous_T (hσσ : ∀ w, σ (σ w) = w) : Continuous (T (k := k) hσσ) :=
  Causal.Gluing.continuous_desc Causal.Gluing.continuous_ι₂ Causal.Gluing.continuous_ι₁

/-- `T` as a homeomorphism (its own inverse). -/
def THomeo (hσσ : ∀ w, σ (σ w) = w) : Causal.Gluing k (k ∘ σ) ≃ₜ Causal.Gluing k (k ∘ σ) where
  toFun := T hσσ
  invFun := T hσσ
  left_inv := T_T hσσ
  right_inv := T_T hσσ
  continuous_toFun := continuous_T hσσ
  continuous_invFun := continuous_T hσσ

/-- `T` as an open partial homeomorphism with source and target `univ`. -/
def TIso (hσσ : ∀ w, σ (σ w) = w) :
    OpenPartialHomeomorph (Causal.Gluing k (k ∘ σ)) (Causal.Gluing k (k ∘ σ)) :=
  (THomeo hσσ).toOpenPartialHomeomorph

omit [TopologicalSpace W] in
@[simp] theorem coe_TIso (hσσ : ∀ w, σ (σ w) = w) : (TIso (k := k) hσσ : _ → _) = T hσσ := rfl

omit [TopologicalSpace W] in
theorem TIso_source (hσσ : ∀ w, σ (σ w) = w) : (TIso (k := k) hσσ).source = univ := rfl

/-- **`T` is an automorphism of the τ-double.** -/
theorem isIso_T (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ)
    (hσσ : ∀ w, σ (σ w) = w) : (double hk hσ).IsIso (double hk hσ) (TIso hσσ) := by
  have hk₂ := isIsoEmbedding_comp hk hσ
  refine ⟨fun z _ => ?_, fun z _ hz e he hze e' he' hze' => ?_⟩
  · rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · show Causal.Gluing.ι₂ k (k ∘ σ) y ∈ SingularChartStructure.glueSing A A k (k ∘ σ) ↔
        Causal.Gluing.ι₁ k (k ∘ σ) y ∈ SingularChartStructure.glueSing A A k (k ∘ σ)
      rw [SingularChartStructure.ι₂_mem_glueSing_iff hk hk₂,
        SingularChartStructure.ι₁_mem_glueSing_iff hk hk₂]
    · show Causal.Gluing.ι₁ k (k ∘ σ) y ∈ SingularChartStructure.glueSing A A k (k ∘ σ) ↔
        Causal.Gluing.ι₂ k (k ∘ σ) y ∈ SingularChartStructure.glueSing A A k (k ∘ σ)
      rw [SingularChartStructure.ι₂_mem_glueSing_iff hk hk₂,
        SingularChartStructure.ι₁_mem_glueSing_iff hk hk₂]
  · rcases Causal.Gluing.exists_ι z with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · haveI : Nonempty Y := ⟨y⟩
      have h₁ := SingularChartStructure.isIsoEmbedding_glue_ι₁ hk hk₂
      have h₂ : A.IsIsoEmbedding (double hk hσ) (T hσσ ∘ Causal.Gluing.ι₁ k (k ∘ σ)) :=
        SingularChartStructure.isIsoEmbedding_glue_ι₂ hk hk₂
      exact h₁.exists_smul_eq_of_comp h₂ hz he hze he' hze'
    · haveI : Nonempty Y := ⟨y⟩
      have h₁ := SingularChartStructure.isIsoEmbedding_glue_ι₂ hk hk₂
      have h₂ : A.IsIsoEmbedding (double hk hσ) (T hσσ ∘ Causal.Gluing.ι₂ k (k ∘ σ)) :=
        SingularChartStructure.isIsoEmbedding_glue_ι₁ hk hk₂
      exact h₁.exists_smul_eq_of_comp h₂ hz he hze he' hze'

omit [TopologicalSpace W] [TopologicalSpace Y] in
/-- `k` and `k ∘ σ` have the same range. -/
theorem range_comp_eq (hσσ : ∀ w, σ (σ w) = w) : range (k ∘ σ) = range k := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨σ w, rfl⟩
  · rintro ⟨w, rfl⟩; exact ⟨σ w, by simp [hσσ]⟩

/-- **The τ-double is Hausdorff** when `Y` is and an open `N ⊇ frontier (range k)` is never met
by both `k w` and `k (σ w)`. -/
theorem t2Space [T2Space Y] (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ)
    (hσσ : ∀ w, σ (σ w) = w) {N : Set Y} (hN : IsOpen N) (hfr : frontier (range k) ⊆ N)
    (hsep : ∀ w, k w ∈ N → k (σ w) ∉ N) : T2Space (Causal.Gluing k (k ∘ σ)) := by
  have hk₂ := isIsoEmbedding_comp hk hσ
  refine (t2Space_gluing_iff hk.isOpenEmbedding hk₂.isOpenEmbedding).2
    ⟨inferInstance, inferInstance, ?_⟩
  rintro x y ⟨hx, hy, hn⟩
  rw [range_comp_eq hσσ] at hy
  obtain ⟨w, h1, h2⟩ := hn N (hN.mem_nhds (hfr hx)) N (hN.mem_nhds (hfr hy))
  exact hsep w h1 h2

/-- **The τ-double has the singular set of two copies of `Y`.** -/
theorem double_sing (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ) :
    (double hk hσ).sing =
      Causal.Gluing.ι₁ k (k ∘ σ) '' A.sing ∪ Causal.Gluing.ι₂ k (k ∘ σ) '' A.sing :=
  rfl

/-- **It is regular when `Y` is.** -/
theorem double_sing_eq_empty (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ)
    (hA : A.sing = ∅) : (double hk hσ).sing = ∅ := by
  rw [double_sing, hA, image_empty, image_empty, union_empty]

/-- The first copy is an embedding of structures. -/
theorem isIsoEmbedding_ι₁ [Nonempty Y] (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ) :
    A.IsIsoEmbedding (double hk hσ) (Causal.Gluing.ι₁ k (k ∘ σ)) :=
  SingularChartStructure.isIsoEmbedding_glue_ι₁ hk (isIsoEmbedding_comp hk hσ)

/-- The second copy is an embedding of structures. -/
theorem isIsoEmbedding_ι₂ [Nonempty Y] (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ) :
    A.IsIsoEmbedding (double hk hσ) (Causal.Gluing.ι₂ k (k ∘ σ)) :=
  SingularChartStructure.isIsoEmbedding_glue_ι₂ hk (isIsoEmbedding_comp hk hσ)

/-- **The glued part `ι₁ ∘ k` is an embedding of structures** of `W`. -/
theorem isIsoEmbedding_ι₁_k [Nonempty Y] (hk : B.IsIsoEmbedding A k)
    (hσ : B.IsIsoEmbedding B σ) :
    B.IsIsoEmbedding (double hk hσ) (Causal.Gluing.ι₁ k (k ∘ σ) ∘ k) :=
  hk.comp (isIsoEmbedding_ι₁ hk hσ)

/-- **The τ-double, assembled** (N60 § 1 (3)–(4), for any `Y`): Hausdorff under the separation
property, regular when `Y` is, its symmetry `T` an automorphism with source `univ`, an involution
with `T ∘ ι₁ = ι₂`, which is `σ` on the glued part. -/
theorem double_spec [T2Space Y] (hk : B.IsIsoEmbedding A k) (hσ : B.IsIsoEmbedding B σ)
    (hσσ : ∀ w, σ (σ w) = w) {N : Set Y} (hN : IsOpen N) (hfr : frontier (range k) ⊆ N)
    (hsep : ∀ w, k w ∈ N → k (σ w) ∉ N) (hA : A.sing = ∅) :
    T2Space (Causal.Gluing k (k ∘ σ)) ∧ (double hk hσ).sing = ∅ ∧
      (double hk hσ).IsIso (double hk hσ) (TIso hσσ) ∧ (TIso (k := k) hσσ).source = univ ∧
      (∀ z, T (k := k) hσσ (T hσσ z) = z) ∧
      T hσσ ∘ Causal.Gluing.ι₁ k (k ∘ σ) = Causal.Gluing.ι₂ k (k ∘ σ) ∧
      ∀ w, T hσσ (Causal.Gluing.ι₁ k (k ∘ σ) (k w)) = Causal.Gluing.ι₁ k (k ∘ σ) (k (σ w)) :=
  ⟨t2Space hk hσ hσσ hN hfr hsep, double_sing_eq_empty hk hσ hA, isIso_T hk hσ hσσ,
    TIso_source hσσ, T_T hσσ, rfl, T_ι₁_k hσσ⟩

end TauDouble


/-! ## The pospos surgery in both de Sitter components -/

namespace PosposBoth

open PosposGlue PosposCausal TorusSwap

/-- **`τK`**: the closed leaf over `R_π u₀` (`u₀ = baseU`), the image of `K` by `τ`. -/
def Kτ (ζ : ℝ) : Set (Tor ζ) := K ζ (rotPi • baseU)

theorem swap_image_K_baseU (ζ : ℝ) : swap '' K ζ baseU = Kτ ζ := swap_image_K baseU

/-- A class of the torus over `X > 0`. -/
def OverPos {ζ : ℝ} (m : Tor ζ) : Prop :=
  ∃ x : HSTorus ζ, orbitMk (Multiplicative ℤ) x = m ∧ x.val ∈ HS.closedDS ∧ 0 < hsTorusX x.val

/-- A class of the torus over `X < 0`. -/
def OverNeg {ζ : ℝ} (m : Tor ζ) : Prop :=
  ∃ x : HSTorus ζ, orbitMk (Multiplicative ℤ) x = m ∧ x.val ∈ HS.closedDS ∧ hsTorusX x.val < 0

variable {ζ : ℝ}

theorem false_of_overPos_overNeg {m : Tor ζ} (h₁ : OverPos m) (h₂ : OverNeg m) : False := by
  obtain ⟨x, rfl, hxc, hxX⟩ := h₁
  obtain ⟨y, hy, -, hyX⟩ := h₂
  obtain ⟨c, hc, hcX⟩ := hsTorusX_of_orbitMk_eq hy.symm hxc
  nlinarith

theorem overNeg_swap {m : Tor ζ} (h : OverPos m) : OverNeg (swap m) := by
  obtain ⟨x, rfl, hxc, hxX⟩ := h
  exact ⟨swapT x, rfl, (HS.smul_mem_closedDS_iff rotPi).2 hxc, by rw [hsTorusX_swapT]; linarith⟩

theorem overPos_swap {m : Tor ζ} (h : OverNeg m) : OverPos (swap m) := by
  obtain ⟨x, rfl, hxc, hxX⟩ := h
  exact ⟨swapT x, rfl, (HS.smul_mem_closedDS_iff rotPi).2 hxc, by rw [hsTorusX_swapT]; linarith⟩

theorem overPos_of_mem_K {m : Tor ζ} (h : m ∈ K ζ baseU) : OverPos m := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨hc, hι⟩ := (mem_closure_leafOver_iff baseU).1 hx
  exact ⟨x, rfl, hc, by rw [← hsTorusX_iota hc, hι]; exact hsTorusX_baseU⟩

theorem overNeg_of_mem_Kτ {m : Tor ζ} (h : m ∈ Kτ ζ) : OverNeg m := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨hc, hι⟩ := (mem_closure_leafOver_iff _).1 hx
  exact ⟨x, rfl, hc, by
    rw [← hsTorusX_iota hc, hι, hsTorusX_rotPi_smul_piece]; exact neg_lt_zero.2 hsTorusX_baseU⟩

theorem disjoint_K_Kτ : Disjoint (K ζ baseU) (Kτ ζ) := by
  exact Set.disjoint_left.2 fun _ h₁ h₂ =>
    false_of_overPos_overNeg (overPos_of_mem_K h₁) (overNeg_of_mem_Kτ h₂)

theorem isCompact_Kτ : IsCompact (Kτ ζ) := by
  rw [← swap_image_K_baseU]
  exact (isCompact_K hsTorusX_baseU).image continuous_swap

/-- **`j₁` lands over `X > 0`**: `π` of `V₋` or of `P V₊`, both in `dS² ∩ {X > 0}`. -/
theorem overPos_piQ {u₀ : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2} (w : W ζ u₀ P) :
    OverPos (piQ ζ u₀ P w) := by
  refine ⟨Q ζ u₀ P w, rfl, ?_, ?_⟩ <;> by_cases hw : (w : HS 2) ∈ VPlus ζ u₀ P
  · rw [val_Q, q_of_mem_VPlus hw]; exact mem_closedDS_of_mem_deSitter hw.2.1
  · rw [val_Q, q_of_notMem_VPlus hw]; exact mem_closedDS_of_mem_deSitter (w.2.resolve_right hw).1
  · rw [val_Q, q_of_mem_VPlus hw]; exact hw.2.2.1
  · rw [val_Q, q_of_notMem_VPlus hw]; exact (w.2.resolve_right hw).2.1

variable (hζ : 0 < ζ) (l : ℝ)

include hζ in
theorem isClosed_Kτ : IsClosed (Kτ ζ) :=
  haveI := t2Space_hsTorusOrbits hζ
  isCompact_Kτ.isClosed

include hζ in
/-- **`τK` lies in `M₁`.** -/
theorem Kτ_subset_M₁ : Kτ ζ ⊆ (M₁ hζ hsTorusX_baseU : Set (Tor ζ)) := by
  exact fun _ h hK => Set.disjoint_left.1 disjoint_K_Kτ hK h

/-- **`M₀ = (K ∪ τK)ᶜ`**, open. -/
def M₀ : Opens (Tor ζ) :=
  ⟨(K ζ baseU ∪ Kτ ζ)ᶜ, ((isClosed_K hζ hsTorusX_baseU).union (isClosed_Kτ hζ)).isOpen_compl⟩

theorem M₀_le : M₀ hζ ≤ M₁ hζ hsTorusX_baseU := by
  exact fun _ h hK => h (Or.inl hK)

theorem swap_mem_M₀_iff {m : Tor ζ} : swap m ∈ M₀ hζ ↔ m ∈ M₀ hζ := by
  have h1 : swap m ∈ K ζ baseU ↔ m ∈ Kτ ζ := by
    rw [← swap_image_K_baseU]
    constructor
    · intro h; exact ⟨swap m, h, swap_swap m⟩
    · rintro ⟨y, hy, rfl⟩; rwa [swap_swap]
  have h2 : swap m ∈ Kτ ζ ↔ m ∈ K ζ baseU := by
    rw [← swap_image_K_baseU]
    constructor
    · rintro ⟨y, hy, hym⟩
      have : y = m := by rw [← swap_swap y, hym, swap_swap]
      rwa [← this]
    · intro h; exact ⟨m, h, rfl⟩
  show swap m ∉ K ζ baseU ∪ Kτ ζ ↔ m ∉ K ζ baseU ∪ Kτ ζ
  rw [mem_union, mem_union, h1, h2, or_comm]

/-- **`τ M₀ = M₀`.** -/
theorem swap_image_M₀ : swap '' (M₀ hζ : Set (Tor ζ)) = M₀ hζ := by
  ext m
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (swap_mem_M₀_iff hζ).2 hy
  · intro h; exact ⟨swap m, (swap_mem_M₀_iff hζ).2 h, swap_swap m⟩

/-- `i₁ '' τK`, compact in the surgered surface. -/
def KτS : Set (Sp hζ l) := i₁ hζ l '' {m | (m : Tor ζ) ∈ Kτ ζ}

theorem isCompact_KτS : IsCompact (KτS hζ l) := by
  have hS : IsCompact {m : M₁ (ζ := ζ) hζ hsTorusX_baseU | (m : Tor ζ) ∈ Kτ ζ} := by
    rw [Subtype.isCompact_iff]
    have he : (Subtype.val '' {m : M₁ (ζ := ζ) hζ hsTorusX_baseU | (m : Tor ζ) ∈ Kτ ζ}) =
        Kτ ζ := by
      ext x
      constructor
      · rintro ⟨m, hm, rfl⟩; exact hm
      · intro hx; exact ⟨⟨x, Kτ_subset_M₁ hζ hx⟩, hx, rfl⟩
    rw [he]
    exact isCompact_Kτ
  exact hS.image (isOpenEmbedding_i₁ hζ l).continuous

/-- **`O = Sp ∖ i₁ '' τK`**, open. -/
def O : Opens (Sp hζ l) :=
  ⟨(KτS hζ l)ᶜ, by
    haveI := PosposGlue.t2Space hζ hsTorusX_baseU (parab_smul_baseU l)
    exact (isCompact_KτS hζ l).isClosed.isOpen_compl⟩

/-- **`τ` on `M₀`.** -/
def σ (m : M₀ hζ) : M₀ hζ := ⟨swap (m : Tor ζ), (swap_mem_M₀_iff hζ).2 m.2⟩

theorem σ_σ (m : M₀ hζ) : σ hζ (σ hζ m) = m := Subtype.ext (swap_swap _)

/-- **`k = i₁ ∘ incl : M₀ → O`.** -/
def k (m : M₀ hζ) : O hζ l :=
  ⟨i₁ hζ l ⟨m, M₀_le hζ m.2⟩, by
    rintro ⟨m', hm', he⟩
    have := (isOpenEmbedding_i₁ hζ l).injective he
    subst this
    exact m.2 (Or.inr hm')⟩

/-- The torus restricted to `M₀`. -/
abbrev BT : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (M₀ hζ) :=
  (hsTorusQuotient hζ).toChart.restrictOpens (M₀ hζ)

/-- The surgered surface restricted to `O`. -/
abbrev AO : SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (O hζ l) :=
  (Surf hζ l).toChart.restrictOpens (O hζ l)

theorem nonempty_M₀ : Nonempty (M₀ hζ) := by
  obtain ⟨w⟩ := nonempty_W hζ hsTorusX_baseU (1 : Causal.Flat.lorentz 2)
  refine ⟨⟨piQ ζ baseU 1 w, ?_⟩⟩
  rintro (h | h)
  · exact piQ_notMem_K hζ w h
  · exact false_of_overPos_overNeg (overPos_piQ w) (overNeg_of_mem_Kτ h)

theorem isIsoEmbedding_k : (BT hζ).IsIsoEmbedding (AO hζ l) (k hζ l) := by
  haveI := nonempty_M₀ hζ
  haveI : Nonempty (M₁ (ζ := ζ) hζ hsTorusX_baseU) :=
    ⟨⟨_, M₀_le hζ (Classical.arbitrary (M₀ hζ)).2⟩⟩
  haveI : Nonempty (O hζ l) := ⟨k hζ l (Classical.arbitrary _)⟩
  have h₁ : (BT hζ).IsIsoEmbedding (Surf hζ l).toChart
      (i₁ hζ l ∘ opensIncl (M₀_le hζ)) :=
    (SingularChartStructure.isIsoEmbedding_opensIncl (hsTorusQuotient hζ).toChart
      (M₀_le hζ)).comp
      (SingularChartStructure.isIsoEmbedding_glue_ι₁ (isIsoEmbedding_j₁ hζ hsTorusX_baseU)
        (isIsoEmbedding_j₂ hζ hsTorusX_baseU (parab_smul_baseU l)))
  have hO : IsOpenEmbedding (Subtype.val : O hζ l → Sp hζ l) :=
    (O hζ l).isOpen.isOpenEmbedding_subtypeVal
  exact SingularChartStructure.IsIsoEmbedding.of_comp
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (O hζ l)) h₁
    ((IsOpenEmbedding.of_comp_iff (k hζ l) hO).1 h₁.isOpenEmbedding)

theorem isIsoEmbedding_σ : (BT hζ).IsIsoEmbedding (BT hζ) (σ hζ) := by
  haveI := nonempty_M₀ hζ
  have hsw : (hsTorusQuotient hζ).toChart.IsIsoEmbedding (hsTorusQuotient hζ).toChart swap :=
    ⟨swapIso ζ, swapIso_source, coe_swapIso, isIso_swapIso hζ⟩
  have h₁ : (BT hζ).IsIsoEmbedding (hsTorusQuotient hζ).toChart (swap ∘ Subtype.val) :=
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (M₀ hζ)).comp hsw
  have hO : IsOpenEmbedding (Subtype.val : M₀ hζ → Tor ζ) :=
    (M₀ hζ).isOpen.isOpenEmbedding_subtypeVal
  exact SingularChartStructure.IsIsoEmbedding.of_comp
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (M₀ hζ)) h₁
    ((IsOpenEmbedding.of_comp_iff (σ hζ) hO).1 h₁.isOpenEmbedding)

/-- **The surface of record of DEC-297**, as the τ-double. -/
abbrev S₂Space : Type := Causal.Gluing (k hζ l) (k hζ l ∘ σ hζ)

/-- **Its HS-structure.** -/
def S₂ : SingularHSStructure (S₂Space hζ l) :=
  SingularHSStructure.ofChart (TauDouble.double (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ))

/-- `ι₁`, `ι₂`. -/
abbrev ι₁ : O hζ l → S₂Space hζ l := Causal.Gluing.ι₁ (k hζ l) (k hζ l ∘ σ hζ)

abbrev ι₂ : O hζ l → S₂Space hζ l := Causal.Gluing.ι₂ (k hζ l) (k hζ l ∘ σ hζ)

/-- **The symmetry `T`.** -/
abbrev Tsym : S₂Space hζ l → S₂Space hζ l := TauDouble.T (k := k hζ l) (σ_σ hζ)

/-- **`S₂` is regular.** -/
theorem S₂_sing : (S₂ hζ l).sing = ∅ := by
  refine TauDouble.double_sing_eq_empty (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ) ?_
  change Subtype.val ⁻¹' (surgered hζ hsTorusX_baseU (parab_smul_baseU l)).sing = ∅
  rw [surgered_sing, preimage_empty]

/-- A class of `M₁` over `X > 0` lies in `M₀`. -/
theorem mem_M₀_of_overPos (m : M₁ (ζ := ζ) hζ hsTorusX_baseU) (h : OverPos (m : Tor ζ)) :
    (m : Tor ζ) ∈ M₀ hζ := by
  rintro (hK | hK)
  · exact m.2 hK
  · exact false_of_overPos_overNeg h (overNeg_of_mem_Kτ hK)

/-- A point of `M₁` whose image is in the strip lies over `X > 0`. -/
theorem overPos_of_mem_range_i₂ (m : M₁ (ζ := ζ) hζ hsTorusX_baseU)
    (h : i₁ hζ l m ∈ range (i₂ hζ l)) : OverPos (m : Tor ζ) := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, rfl, -⟩ :=
    (Causal.Gluing.ι₁_eq_ι₂_iff (injective_j₁' hζ l) (injective_j₂' hζ l)).1 hv.symm
  exact overPos_piQ w

/-- **The complement of the glued part in `O` is the cut leaf `i₂ '' ℓ`.** -/
theorem exists_leaf_of_notMem_range_k (q : O hζ l) (hq : q ∉ range (k hζ l)) :
    ∃ v : V hζ hsTorusX_baseU (parab_smul_baseU l), (v : HS 2) ∈ leaf baseU ∧
      (q : Sp hζ l) = i₂ hζ l v := by
  have hO := q.2
  rcases Causal.Gluing.exists_ι (q : Sp hζ l) with ⟨m, hm⟩ | ⟨v, hv⟩
  · exfalso
    have hτ : (m : Tor ζ) ∉ Kτ ζ := fun h => hO ⟨m, h, hm⟩
    have hK : (m : Tor ζ) ∉ K ζ baseU := m.2
    exact hq ⟨⟨m, fun h => h.elim hK hτ⟩, Subtype.ext hm⟩
  · refine ⟨v, mem_leaf_of_mem_V_notMem_W v.2 fun hvW => hq ?_, hv.symm⟩
    set w : W ζ baseU (PosposGlue.parab l) := ⟨v, hvW⟩
    have he : i₁ hζ l (j₁ hζ hsTorusX_baseU w) = (q : Sp hζ l) := by
      rw [← hv]; exact Causal.Gluing.ι₁_j₁ w
    refine ⟨⟨_, mem_M₀_of_overPos hζ (j₁ hζ hsTorusX_baseU w) (overPos_piQ w)⟩, Subtype.ext ?_⟩
    exact he

/-- The strip part `{q | q ∈ i₂ '' V}` of `O`. -/
def NStrip : Set (O hζ l) := {q | (q : Sp hζ l) ∈ range (i₂ hζ l)}

/-- **The separation property of the τ-double** (the hypothesis of `TauDouble.t2Space`): the open
strip part contains the frontier of the glued part, and `w`, `τ w` never both land in it (both
would be over `X > 0`, `X ∘ R_π = −X`). -/
theorem separation :
    IsOpen (NStrip hζ l) ∧ frontier (range (k hζ l)) ⊆ NStrip hζ l ∧
      ∀ w, k hζ l w ∈ NStrip hζ l → k hζ l (σ hζ w) ∉ NStrip hζ l := by
  refine ⟨(isOpenEmbedding_i₂ hζ l).isOpen_range.preimage continuous_subtype_val, ?_, ?_⟩
  · intro q hq
    rw [(isIsoEmbedding_k hζ l).isOpenEmbedding.isOpen_range.frontier_eq] at hq
    obtain ⟨v, -, hv⟩ := exists_leaf_of_notMem_range_k hζ l q hq.2
    exact ⟨v, hv.symm⟩
  · intro w h1 h2
    have p1 := overPos_of_mem_range_i₂ hζ l ⟨w, M₀_le hζ w.2⟩ h1
    have p2 := overPos_of_mem_range_i₂ hζ l ⟨_, M₀_le hζ (σ hζ w).2⟩ h2
    exact false_of_overPos_overNeg p2 (overNeg_swap p1)

/-- **`S₂` is Hausdorff.** -/
theorem t2Space_S₂ : T2Space (S₂Space hζ l) := by
  haveI := PosposGlue.t2Space hζ hsTorusX_baseU (parab_smul_baseU l)
  exact TauDouble.t2Space (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ) (σ_σ hζ)
    (separation hζ l).1 (separation hζ l).2.1 (separation hζ l).2.2

/-- **`T` is an HS-automorphism of `S₂`.** -/
theorem isIso_Tsym : (S₂ hζ l).IsIso (S₂ hζ l) (TauDouble.TIso (k := k hζ l) (σ_σ hζ)) := by
  exact TauDouble.isIso_T (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ) (σ_σ hζ)

/-! ### The pieces of `S₂` (DEC-297's surface) -/

theorem injective_k : Function.Injective (k hζ l) :=
  (isIsoEmbedding_k hζ l).isOpenEmbedding.injective

theorem injective_kσ : Function.Injective (k hζ l ∘ σ hζ) :=
  (TauDouble.isIsoEmbedding_comp (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ)).isOpenEmbedding.injective

theorem ι₁_eq_ι₂_iff {x y : O hζ l} :
    ι₁ hζ l x = ι₂ hζ l y ↔ ∃ w, k hζ l w = x ∧ k hζ l (σ hζ w) = y :=
  Causal.Gluing.ι₁_eq_ι₂_iff (injective_k hζ l) (injective_kσ hζ l)

/-- **The cut leaf** `i₂ '' ℓ`, in `O`. -/
def cutLeaf : Set (O hζ l) :=
  {q | ∃ v : V hζ hsTorusX_baseU (parab_smul_baseU l), (v : HS 2) ∈ leaf baseU ∧
    (q : Sp hζ l) = i₂ hζ l v}

/-- **`O` is the glued part `i₁ '' M₀` and the cut leaf**, disjoint. -/
theorem compl_range_k : (range (k hζ l))ᶜ = cutLeaf hζ l := by
  ext q
  refine ⟨exists_leaf_of_notMem_range_k hζ l q, ?_⟩
  rintro ⟨v, hv, hq⟩ ⟨m, rfl⟩
  obtain ⟨w, -, rfl⟩ :=
    (Causal.Gluing.ι₁_eq_ι₂_iff (injective_j₁' hζ l) (injective_j₂' hζ l)).1 hq
  exact Set.disjoint_left.1 (leaf_disjoint_W hsTorusX_baseU ζ (PosposGlue.parab l)) hv w.2

/-- The glued part is the same in both copies. -/
theorem image_ι₂_range_k : ι₂ hζ l '' range (k hζ l) = ι₁ hζ l '' range (k hζ l) := by
  ext z
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨k hζ l (σ hζ m), ⟨_, rfl⟩, (TauDouble.swap_compat (σ_σ hζ) m).symm⟩
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨k hζ l (σ hζ m), ⟨_, rfl⟩, (TauDouble.ι₁_k m).symm⟩

/-- **Faithfulness to DEC-297, the decomposition**: `S₂` is the disjoint union of the torus part
`ι₁ '' (i₁ '' M₀)`, the cut leaf of the first copy and the cut leaf of the second copy. -/
theorem decomposition :
    ι₁ hζ l '' range (k hζ l) ∪ ι₁ hζ l '' cutLeaf hζ l ∪ ι₂ hζ l '' cutLeaf hζ l = univ ∧
      Disjoint (ι₁ hζ l '' range (k hζ l)) (ι₁ hζ l '' cutLeaf hζ l) ∧
      Disjoint (ι₁ hζ l '' range (k hζ l)) (ι₂ hζ l '' cutLeaf hζ l) ∧
      Disjoint (ι₁ hζ l '' cutLeaf hζ l) (ι₂ hζ l '' cutLeaf hζ l) := by
  have hc : ∀ q : O hζ l, q ∈ range (k hζ l) ∨ q ∈ cutLeaf hζ l := fun q => by
    by_cases h : q ∈ range (k hζ l)
    · exact Or.inl h
    · right; rw [← compl_range_k]; exact h
  have hn : ∀ q : O hζ l, q ∈ cutLeaf hζ l → q ∉ range (k hζ l) := fun q h => by
    rw [← compl_range_k] at h; exact h
  refine ⟨eq_univ_of_forall fun z => ?_, ?_, ?_, ?_⟩
  · rcases Causal.Gluing.exists_ι z with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rcases hc q with h | h
      · exact Or.inl (Or.inl ⟨q, h, rfl⟩)
      · exact Or.inl (Or.inr ⟨q, h, rfl⟩)
    · rcases hc q with h | h
      · rw [← image_ι₂_range_k]; exact Or.inl (Or.inl ⟨q, h, rfl⟩)
      · exact Or.inr ⟨q, h, rfl⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
    have := Causal.Gluing.injective_ι₁ (injective_k hζ l) (injective_kσ hζ l) he
    subst this
    exact hn _ hq' hq
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, -, rfl⟩ ⟨q', hq', he⟩
    obtain ⟨w, -, rfl⟩ := (ι₁_eq_ι₂_iff hζ l).1 he.symm
    exact hn _ hq' ⟨_, rfl⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', -, he⟩
    obtain ⟨w, rfl, -⟩ := (ι₁_eq_ι₂_iff hζ l).1 he.symm
    exact hn _ hq ⟨_, rfl⟩

/-- **`T` exchanges the two cut leaves.** -/
theorem Tsym_image_cutLeaf :
    Tsym hζ l '' (ι₁ hζ l '' cutLeaf hζ l) = ι₂ hζ l '' cutLeaf hζ l := by
  rw [image_image]; rfl

/-- **The torus part is the torus minus `K ∪ τK`**: `ι₁ ∘ k` is an embedding of structures of the
HS-torus restricted to `M₀ = (K ∪ τK)ᶜ` into `S₂`, with range `ι₁ '' (i₁ '' M₀)`. -/
theorem isIsoEmbedding_torusPart :
    (BT hζ).IsIsoEmbedding (S₂ hζ l).toChart (ι₁ hζ l ∘ k hζ l) := by
  haveI := nonempty_M₀ hζ
  haveI : Nonempty (O hζ l) := ⟨k hζ l (Classical.arbitrary _)⟩
  exact TauDouble.isIsoEmbedding_ι₁_k (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ)

/-- **The first strip is glued by `P_λ`** (DEC-296): a point of the strip `V₊` of the first copy is
the class of `P_λ w`, one of `V₋` the class of `w`. -/
theorem strip_one {w : W ζ baseU (PosposGlue.parab l)} {q : O hζ l}
    (hq : (q : Sp hζ l) = i₂ hζ l (j₂ hζ hsTorusX_baseU (parab_smul_baseU l) w)) :
    ((w : HS 2) ∈ VPlus ζ baseU (PosposGlue.parab l) → ∃ x : HSTorus ζ,
        x.val = PosposGlue.parab l • (w : HS 2) ∧ ∃ m : M₀ hζ,
          (m : Tor ζ) = orbitMk (Multiplicative ℤ) x ∧ ι₁ hζ l q = ι₁ hζ l (k hζ l m)) ∧
      ((w : HS 2) ∈ VMinus ζ baseU → ∃ x : HSTorus ζ, x.val = (w : HS 2) ∧ ∃ m : M₀ hζ,
          (m : Tor ζ) = orbitMk (Multiplicative ℤ) x ∧ ι₁ hζ l q = ι₁ hζ l (k hζ l m)) := by
  set m : M₀ hζ := ⟨_, mem_M₀_of_overPos hζ (j₁ hζ hsTorusX_baseU w) (overPos_piQ w)⟩
  have hqm : q = k hζ l m := Subtype.ext (hq.trans (Causal.Gluing.ι₁_j₁ w).symm)
  refine ⟨fun hw => ⟨Q ζ baseU _ w, by rw [val_Q, q_of_mem_VPlus hw], m, rfl, by rw [hqm]⟩,
    fun hw => ⟨Q ζ baseU _ w, by
      rw [val_Q, q_of_notMem_VPlus (Set.disjoint_left.1 (disjoint_VMinus_VPlus _ _ _) hw)],
      m, rfl, by rw [hqm]⟩⟩

/-- **The second strip is `R_π V`, glued by `τ P_λ τ⁻¹`** (DEC-297): a point of the strip `V₊` of
the second copy is the class of `(R_π P_λ R_π⁻¹) (R_π w)`, one of `V₋` the class of `R_π w`. -/
theorem strip_two {w : W ζ baseU (PosposGlue.parab l)} {q : O hζ l}
    (hq : (q : Sp hζ l) = i₂ hζ l (j₂ hζ hsTorusX_baseU (parab_smul_baseU l) w)) :
    ((w : HS 2) ∈ VPlus ζ baseU (PosposGlue.parab l) → ∃ x : HSTorus ζ,
        x.val = (rotPi * PosposGlue.parab l * rotPi⁻¹) • (rotPi • (w : HS 2)) ∧ ∃ m : M₀ hζ,
          (m : Tor ζ) = orbitMk (Multiplicative ℤ) x ∧ ι₂ hζ l q = ι₁ hζ l (k hζ l m)) ∧
      ((w : HS 2) ∈ VMinus ζ baseU → ∃ x : HSTorus ζ, x.val = rotPi • (w : HS 2) ∧
        ∃ m : M₀ hζ, (m : Tor ζ) = orbitMk (Multiplicative ℤ) x ∧
          ι₂ hζ l q = ι₁ hζ l (k hζ l m)) := by
  set m : M₀ hζ := ⟨_, mem_M₀_of_overPos hζ (j₁ hζ hsTorusX_baseU w) (overPos_piQ w)⟩
  have hqm : q = k hζ l m := Subtype.ext (hq.trans (Causal.Gluing.ι₁_j₁ w).symm)
  have h2 : ι₂ hζ l q = ι₁ hζ l (k hζ l (σ hζ m)) := by
    rw [hqm]; exact TauDouble.swap_compat (σ_σ hζ) m
  refine ⟨fun hw => ⟨swapT (Q ζ baseU _ w), ?_, σ hζ m, rfl, h2⟩,
    fun hw => ⟨swapT (Q ζ baseU _ w), ?_, σ hζ m, rfl, h2⟩⟩
  · rw [swapT_val, val_Q, q_of_mem_VPlus hw, mul_smul, mul_smul, inv_smul_smul]
  · rw [swapT_val, val_Q,
      q_of_notMem_VPlus (Set.disjoint_left.1 (disjoint_VMinus_VPlus _ _ _) hw)]

/-! ### The two surgered de Sitter regions -/

/-- A class of `M₁` whose image lies in `region` is over `X > 0`. -/
theorem overPos_of_mem_region (m : M₁ (ζ := ζ) hζ hsTorusX_baseU)
    (h : i₁ hζ l m ∈ region hζ l) : OverPos (m : Tor ζ) := by
  rcases h with h | ⟨m', ⟨x, hx, hxm⟩, he⟩
  · exact overPos_of_mem_range_i₂ hζ l m h
  · have := (isOpenEmbedding_i₁ hζ l).injective he
    subst this
    exact ⟨x, hxm, mem_closedDS_of_mem_deSitter hx.2.1, hx.2.2⟩

/-- A class of `M₁` whose image lies in `regionMinus` is over `X < 0`. -/
theorem overNeg_of_mem_regionMinus (m : M₁ (ζ := ζ) hζ hsTorusX_baseU)
    (h : i₁ hζ l m ∈ regionMinus hζ l) : OverNeg (m : Tor ζ) := by
  obtain ⟨m', ⟨x, hxm, hxd, hxX⟩, he⟩ := h
  have := (isOpenEmbedding_i₁ hζ l).injective he
  subst this
  exact ⟨x, hxm, mem_closedDS_of_mem_deSitter hxd, hxX⟩

/-- A class of `M₁` over `dS² ∩ {X > 0}` lies in `region` (`cover_region` in a chart). -/
theorem mem_region_of_deSitter (m : M₁ (ζ := ζ) hζ hsTorusX_baseU) (x : HSTorus ζ)
    (hx : orbitMk (Multiplicative ℤ) x = (m : Tor ζ)) (hd : x.val ∈ HS.piece 2 .deSitter)
    (hX : 0 < hsTorusX x.val) : i₁ hζ l m ∈ region hζ l := by
  obtain ⟨e, he, hme⟩ := (Surf hζ l).exists_chart (sing_free hζ l (i₁ hζ l m))
  set z : U₁ hζ := ⟨x, show orbitMk (Multiplicative ℤ) x ∈ _ by rw [hx]; exact m.2⟩
  have hmz : (⟨orbitMk (Multiplicative ℤ) (z : HSTorus ζ), z.2⟩ :
      M₁ (ζ := ζ) hζ hsTorusX_baseU) = m := Subtype.ext hx
  obtain ⟨ψ, -, hψ, g, hg⟩ := chart_rel_torus hζ l he z (by rw [hmz]; exact hme)
  have he' : e (i₁ hζ l m) = g • x.val := by
    have := hg.self_of_nhds
    rw [hψ z, hmz] at this
    exact this
  have hdS : e (i₁ hζ l m) ∈ HS.piece 2 .deSitter := by
    rw [he']; exact (HS.smul_mem_piece_iff g).2 hd
  rcases cover_region hζ l he hme hdS with h | h
  · exact h
  · exact (false_of_overPos_overNeg ⟨x, hx, mem_closedDS_of_mem_deSitter hd, hX⟩
      (overNeg_of_mem_regionMinus hζ l m h)).elim

/-- **`region ⊆ O`.** -/
theorem region_subset_O : region hζ l ⊆ (O hζ l : Set (Sp hζ l)) := by
  rintro p hp ⟨m, hm, rfl⟩
  exact false_of_overPos_overNeg (overPos_of_mem_region hζ l m hp) (overNeg_of_mem_Kτ hm)

/-- `region` in `O`. -/
def regionO : Set (O hζ l) := Subtype.val ⁻¹' region hζ l

/-- **`D′_I`**: the surgered region of the first copy. -/
def DI : Set (S₂Space hζ l) := ι₁ hζ l '' regionO hζ l

/-- **`D′_J`**: the surgered region of the second copy. -/
def DJ : Set (S₂Space hζ l) := ι₂ hζ l '' regionO hζ l

theorem isOpen_DI : IsOpen (DI hζ l) :=
  Causal.Gluing.isOpenMap_ι₁ (isIsoEmbedding_k hζ l).isOpenEmbedding
    (TauDouble.isIsoEmbedding_comp (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ)).isOpenEmbedding
    _ ((isOpen_region hζ l).preimage continuous_subtype_val)

theorem isOpen_DJ : IsOpen (DJ hζ l) :=
  Causal.Gluing.isOpenMap_ι₂ (isIsoEmbedding_k hζ l).isOpenEmbedding
    (TauDouble.isIsoEmbedding_comp (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ)).isOpenEmbedding
    _ ((isOpen_region hζ l).preimage continuous_subtype_val)

/-- **`D′_I` and `D′_J` are disjoint**: a point of both would be `w` and `τ w` both over `X > 0`. -/
theorem disjoint_DI_DJ : Disjoint (DI hζ l) (DJ hζ l) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
  obtain ⟨w, rfl, rfl⟩ := (ι₁_eq_ι₂_iff hζ l).1 he.symm
  have p1 := overPos_of_mem_region hζ l ⟨w, M₀_le hζ w.2⟩ ha
  have p2 := overPos_of_mem_region hζ l ⟨_, M₀_le hζ (σ hζ w).2⟩ hb
  exact false_of_overPos_overNeg p2 (overNeg_swap p1)

theorem Tsym_image_DI : Tsym hζ l '' DI hζ l = DJ hζ l := by
  rw [DI, image_image]; rfl

theorem Tsym_image_DJ : Tsym hζ l '' DJ hζ l = DI hζ l := by
  rw [DJ, image_image]; rfl

/-- A point of `regionMinus ∩ O` is `k m` for `m` whose `τ`-image goes into `region`. -/
theorem exists_k_of_mem_regionMinus (q : O hζ l) (hq : (q : Sp hζ l) ∈ regionMinus hζ l) :
    ∃ m : M₀ hζ, k hζ l m = q ∧ k hζ l (σ hζ m) ∈ regionO hζ l := by
  obtain ⟨m', ⟨x, hxm, hxd, hxX⟩, he⟩ := hq
  have hτ : (m' : Tor ζ) ∉ Kτ ζ := fun h => q.2 ⟨m', h, he⟩
  set m : M₀ hζ := ⟨m', fun h => h.elim m'.2 hτ⟩
  refine ⟨m, Subtype.ext he, ?_⟩
  refine mem_region_of_deSitter hζ l ⟨_, M₀_le hζ (σ hζ m).2⟩ (swapT x) ?_ ?_ ?_
  · show orbitMk _ (swapT x) = swap (m' : Tor ζ)
    rw [← hxm]; rfl
  · rw [swapT_val]; exact rotPi_smul_mem_piece_iff.2 hxd
  · rw [hsTorusX_swapT]; linarith

/-- **Every point that a chart of `S₂` sends into `dS²` lies in `D′_I ∪ D′_J`.** -/
theorem cover_DI_DJ {e : OpenPartialHomeomorph (S₂Space hζ l) (HS 2)} (he : e ∈ (S₂ hζ l).atlas)
    {p : S₂Space hζ l} (hp : p ∈ e.source) (hdS : e p ∈ HS.piece 2 .deSitter) :
    p ∈ DI hζ l ∪ DJ hζ l := by
  rcases he with ⟨e₀, ⟨e₁, he₁, hn, rfl⟩, hn', rfl⟩ | ⟨e₀, ⟨e₁, he₁, hn, rfl⟩, hn', rfl⟩
  · obtain ⟨y, hy, rfl⟩ := SingularChartStructure.exists_of_mem_transChart_source _ hn' _ hp
    rw [SingularChartStructure.transChart_apply, OpenPartialHomeomorph.subtypeRestr_coe] at hdS
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
    rcases cover_region hζ l he₁ hy hdS with h | h
    · exact Or.inl ⟨y, h, rfl⟩
    · obtain ⟨m, rfl, hm⟩ := exists_k_of_mem_regionMinus hζ l y h
      exact Or.inr ⟨_, hm, (TauDouble.ι₁_k m).symm⟩
  · obtain ⟨y, hy, rfl⟩ := SingularChartStructure.exists_of_mem_transChart_source _ hn' _ hp
    rw [SingularChartStructure.transChart_apply, OpenPartialHomeomorph.subtypeRestr_coe] at hdS
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
    rcases cover_region hζ l he₁ hy hdS with h | h
    · exact Or.inr ⟨y, h, rfl⟩
    · obtain ⟨m, rfl, hm⟩ := exists_k_of_mem_regionMinus hζ l y h
      exact Or.inl ⟨_, hm, (TauDouble.swap_compat (σ_σ hζ) m).symm⟩

theorem DI_nonempty : (DI hζ l).Nonempty := by
  obtain ⟨p, hp⟩ := region_nonempty hζ l
  exact ⟨_, ⟨p, region_subset_O hζ l hp⟩, hp, rfl⟩

theorem DJ_nonempty : (DJ hζ l).Nonempty := by
  obtain ⟨p, hp⟩ := region_nonempty hζ l
  exact ⟨_, ⟨p, region_subset_O hζ l hp⟩, hp, rfl⟩

/-! ### The assembly -/

/-- **(1) The data**: `τK = τ K` is the closed leaf over `R_π u₀`, compact, inside `M₁`;
`M₀ = (K ∪ τK)ᶜ` is open and `τ`-invariant; `O = Sp ∖ i₁ '' τK` is open and contains `D′`. -/
theorem data_spec :
    swap '' K ζ baseU = K ζ (rotPi • baseU) ∧ Kτ ζ ⊆ (M₁ hζ hsTorusX_baseU : Set (Tor ζ)) ∧
      IsCompact (Kτ ζ) ∧ IsOpen (M₀ hζ : Set (Tor ζ)) ∧
      swap '' (M₀ hζ : Set (Tor ζ)) = M₀ hζ ∧ IsOpen (O hζ l : Set (Sp hζ l)) ∧
      region hζ l ⊆ (O hζ l : Set (Sp hζ l)) :=
  ⟨swap_image_K_baseU ζ, Kτ_subset_M₁ hζ, isCompact_Kτ, (M₀ hζ).isOpen, swap_image_M₀ hζ,
    (O hζ l).isOpen, region_subset_O hζ l⟩

/-- **The pospos surgery in both de Sitter components** (DEC-297, N60 § 1), for every `ζ > 0` and
every `λ`: the τ-double `S₂` of DEC-296's surgered surface is (2) built from two embeddings of
structures `k`, `k ∘ τ` of the torus restricted to `M₀ = (K ∪ τK)ᶜ`; (3) Hausdorff and regular;
(4) its symmetry `T` (the swap of the two copies) is an HS-automorphism with source `univ`, an
involution with `T ∘ ι₁ = ι₂`, which is `τ` on the torus part; (6) the two surgered regions
`D′_I = ι₁ '' D′`, `D′_J = ι₂ '' D′ = T '' D′_I` are open, disjoint, not empty, and contain every
point that a chart sends into `dS²`. -/
theorem both_spec :
    (BT hζ).IsIsoEmbedding (AO hζ l) (k hζ l) ∧
      (BT hζ).IsIsoEmbedding (AO hζ l) (k hζ l ∘ σ hζ) ∧
      T2Space (S₂Space hζ l) ∧ (S₂ hζ l).sing = ∅ ∧
      (S₂ hζ l).IsIso (S₂ hζ l) (TauDouble.TIso (k := k hζ l) (σ_σ hζ)) ∧
      (TauDouble.TIso (k := k hζ l) (σ_σ hζ)).source = univ ∧
      (∀ z, Tsym hζ l (Tsym hζ l z) = z) ∧ Tsym hζ l ∘ ι₁ hζ l = ι₂ hζ l ∧
      (∀ m : M₀ hζ, Tsym hζ l (ι₁ hζ l (k hζ l m)) = ι₁ hζ l (k hζ l (σ hζ m))) ∧
      IsOpen (DI hζ l) ∧ IsOpen (DJ hζ l) ∧ Disjoint (DI hζ l) (DJ hζ l) ∧
      Tsym hζ l '' DI hζ l = DJ hζ l ∧ (DI hζ l).Nonempty ∧
      (∀ e ∈ (S₂ hζ l).atlas, ∀ p ∈ e.source, e p ∈ HS.piece 2 .deSitter →
        p ∈ DI hζ l ∪ DJ hζ l) :=
  ⟨isIsoEmbedding_k hζ l,
    TauDouble.isIsoEmbedding_comp (isIsoEmbedding_k hζ l) (isIsoEmbedding_σ hζ),
    t2Space_S₂ hζ l, S₂_sing hζ l, isIso_Tsym hζ l, TauDouble.TIso_source _,
    TauDouble.T_T _, rfl, TauDouble.T_ι₁_k _, isOpen_DI hζ l, isOpen_DJ hζ l,
    disjoint_DI_DJ hζ l, Tsym_image_DI hζ l, DI_nonempty hζ l,
    fun _ he _ hp hdS => cover_DI_DJ hζ l he hp hdS⟩

/-- **(5) Faithfulness to DEC-297**: `S₂` is the disjoint union of the torus part, HS-isomorphic
to the torus minus `K ∪ τK` through `ι₁ ∘ k`, of the cut leaf of the first copy (whose strip is
glued by `P_λ`, `strip_one`) and of the cut leaf of the second copy, its image by `T` (whose strip
is `R_π V`, glued by `R_π P_λ R_π⁻¹`, `strip_two`). -/
theorem faithful_spec :
    (BT hζ).IsIsoEmbedding (S₂ hζ l).toChart (ι₁ hζ l ∘ k hζ l) ∧
      range (ι₁ hζ l ∘ k hζ l) = ι₁ hζ l '' range (k hζ l) ∧
      (range (k hζ l))ᶜ = cutLeaf hζ l ∧
      ι₁ hζ l '' range (k hζ l) ∪ ι₁ hζ l '' cutLeaf hζ l ∪ ι₂ hζ l '' cutLeaf hζ l = univ ∧
      Disjoint (ι₁ hζ l '' range (k hζ l)) (ι₁ hζ l '' cutLeaf hζ l) ∧
      Disjoint (ι₁ hζ l '' range (k hζ l)) (ι₂ hζ l '' cutLeaf hζ l) ∧
      Disjoint (ι₁ hζ l '' cutLeaf hζ l) (ι₂ hζ l '' cutLeaf hζ l) ∧
      Tsym hζ l '' (ι₁ hζ l '' cutLeaf hζ l) = ι₂ hζ l '' cutLeaf hζ l :=
  ⟨isIsoEmbedding_torusPart hζ l, range_comp _ _, compl_range_k hζ l,
    (decomposition hζ l).1, (decomposition hζ l).2.1, (decomposition hζ l).2.2.1,
    (decomposition hζ l).2.2.2, Tsym_image_cutLeaf hζ l⟩

/-- The content of the instance at one `λ` (`ζ = 1`). -/
theorem one_instance_at (l : ℝ) :
    T2Space (S₂Space one_pos l) ∧ (S₂ one_pos l).sing = ∅ ∧
      (∀ z, Tsym one_pos l (Tsym one_pos l z) = z) ∧
      Tsym one_pos l '' DI one_pos l = DJ one_pos l ∧
      Tsym one_pos l '' DJ one_pos l = DI one_pos l ∧ Disjoint (DI one_pos l) (DJ one_pos l) ∧
      ∃ p ∈ DI one_pos l, Tsym one_pos l p ∈ DJ one_pos l := by
  obtain ⟨p, hp⟩ := DI_nonempty one_pos l
  refine ⟨t2Space_S₂ one_pos l, S₂_sing one_pos l, TauDouble.T_T _, Tsym_image_DI one_pos l,
    Tsym_image_DJ one_pos l, disjoint_DI_DJ one_pos l, p, hp, ?_⟩
  rw [← Tsym_image_DI]
  exact ⟨p, hp, rfl⟩

/-- **Instance** (`ζ = 1`, at `λ = −1` and at `λ = 1`, one on each side of the threshold
`−tanh(1/4)`, without naming either the printed « negative way »): `S₂` is Hausdorff and regular,
`T` is an involution exchanging `D′_I` and `D′_J`, which are disjoint, with a point `p ∈ D′_I`
and `T p ∈ D′_J`. -/
theorem both_one_instance :
    (T2Space (S₂Space one_pos (-1)) ∧ (S₂ one_pos (-1)).sing = ∅ ∧
      (∀ z, Tsym one_pos (-1) (Tsym one_pos (-1) z) = z) ∧
      Tsym one_pos (-1) '' DI one_pos (-1) = DJ one_pos (-1) ∧
      Tsym one_pos (-1) '' DJ one_pos (-1) = DI one_pos (-1) ∧
      Disjoint (DI one_pos (-1)) (DJ one_pos (-1)) ∧
      ∃ p ∈ DI one_pos (-1), Tsym one_pos (-1) p ∈ DJ one_pos (-1)) ∧
    (T2Space (S₂Space one_pos 1) ∧ (S₂ one_pos 1).sing = ∅ ∧
      (∀ z, Tsym one_pos 1 (Tsym one_pos 1 z) = z) ∧
      Tsym one_pos 1 '' DI one_pos 1 = DJ one_pos 1 ∧
      Tsym one_pos 1 '' DJ one_pos 1 = DI one_pos 1 ∧
      Disjoint (DI one_pos 1) (DJ one_pos 1) ∧
      ∃ p ∈ DI one_pos 1, Tsym one_pos 1 p ∈ DJ one_pos 1) :=
  ⟨one_instance_at (-1), one_instance_at 1⟩

end PosposBoth

end GX
