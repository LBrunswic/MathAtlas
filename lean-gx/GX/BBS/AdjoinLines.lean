import GX.BBS.KStructureFamilyGlue
import GX.BBS.AdSBTZSingular
import GX.BBS.GerochSing
import GX.BBS.RestrictOpen

/-!
# Singular lines of `ℬ` adjoined to an AdS spacetime (BBS § 7.3): `M̂ = M ∪ ⋃ᵢ rᵢ` is a singular AdS spacetime with regular part `M`, its singular lines are the `rᵢ`, future or past BTZ-like as in `ℬ`

Target `T-bbs-s7-pp-adjoin` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N73 § 3). Source `papers/bbs/legacy/labeled/colI_v1.tex`, the last display of
the proof of `bbsprop:pp` (l.3243–3297). No label is marked here: `bbsprop:pp` is marked in `GX.BBS.SurfaceComplete`, and this
file has neither `Ω` nor the rays (SCOPE). 0 `sorry`, standard axioms only.

> So if we put $\hat M=(\Omega\cup\bigcup r(c)\cup\bigcup r_-(c))/\pi_1(S)$ then a neighborhood of
> $r(c)$ in $\hat M$ is isometric to a neighborhood of $l_1$ in $M(\gamma_1,\gamma_2)$, and is thus a
> BTZ-type singularity (and analogously $r_-(c)$ is a white hole singularity).

The step proved: from the neighbourhoods to the spacetime. `M` stands for `Ω/π₁(S)`, `ℬ_ζ`
(`GX.adsBTZSpaceStructure`) for `M(γ₁, γ₂)` with its two lines.

## Main declarations

* **The data**, `GX.AdjoinLinesData I M`, any set `I`: `M` a Hausdorff AdS spacetime (`M` in any
  universe) with empty singular set; for `i ∈ I` a piece `GX.AdSBTZPiece`: an open `V_i` of
  `ℬ = AdSBTZSpace φ₁ ζ`, any `φ₁` and `ζ > 0` that may depend on `i`, that meets one of the two lines of
  `ℬ` (`fut`: which one) in a connected non-empty `r_i` and does not meet the other; an isometric
  embedding `j_i : V_i ∖ r_i → M`.
* **The conditions of separation**, `GX.AdjoinLinesData.IsSeparated`: no sequence of `V_i ∖ r_i` that
  tends to a point of `r_i` has an image that converges in `M`; points of `r_i` and `r_k`, `i ≠ k`, have
  neighbourhoods with disjoint images. With nets for sequences:
  `GX.AdjoinLinesData.isSeparated_iff_filter`.
* **`GX.AdjoinLinesData.printed`, the statement**: `M̂` (`GX.AdjoinLinesData.Space`, `.str`) is a
  Hausdorff singular AdS spacetime; `M` embeds isometrically onto its regular part, which is dense; every
  `V_i` embeds isometrically as an open set, by `j_i` on `V_i ∖ r_i`; the singular set is the disjoint
  union of the `r_i`; the singular lines are the `r_i` and their connected non-empty parts; every point of
  `r_i` is of class `{btzFuture}` for the future line and `{btzPast}` for the past line, and so are all its
  links; there is no interaction.
* **The conditions are exact**: `GX.AdjoinLinesData.t2Space_iff`, `M̂` is Hausdorff iff `IsSeparated`.
  All the other clauses but the first hold without them.
* **Future and past**: `GX.AdjoinLinesData.local_futures`, in small neighbourhoods of a point of a future
  line there is no future and the past is connected; the reverse for a past line.
* **To recognise `M̂`**: `GX.AdjoinLinesData.exists_homeomorph`, a singular AdS spacetime covered by
  compatible embeddings of `M` and of the `V_i`, with disjoint images of the `r_i`, is isomorphic to `M̂`.
* **Instance**, every `φ₁`, `ζ > 0`: `GX.adsBTZAdjoinTwo_instance`, `M = E/⟨γ₀⟩`, two pieces, one for each
  line: every hypothesis holds and `M̂` is isomorphic to `ℬ`, the adjoined lines going to `c₊` and `c`.
  For any open sets of one `ℬ`: `GX.adsBTZAdjoin`.
* **The second condition is needed**: `GX.adsBTZAdjoin_doubled`, one half of `ℬ` taken twice; everything
  else holds and `M̂` is not Hausdorff.
* **General tools**, for any `(G, X)`: `GX.OverBase.glueData` (pieces glued over a base, a
  `FamilyGlueData`; `GX.OverBase.isFamilyIso`) and `GX.Adjoin` (the singular sets of any pieces adjoined
  to a structure: `sing_eq`, `t2Space_iff`, `exists_homeomorph`);
  `GX.SingularChartStructure.IsIsoEmbedding.isSingLinePointVia`; `GX.SingularChartStructure.ulift`;
  `GX.IsTopologicalManifold.firstCountableTopology`.

## Hypothesis checklist

| N73 § 3 / roadmap | here |
|---|---|
| `M` a Hausdorff AdS spacetime with no singular point | ✓ `IsSingularAdSSpacetime M A`, `A.sing = ∅`; ⚠ `[Nonempty M]` in `printed`, automatic when `I` is not empty |
| `V_i` an open set of `ℬ_{ζ_i}`, any `ζ_i > 0` | ✓ and any `φ₁` |
| meets one of its two lines in a connected non-empty `r_i`, not the other | ✓ `conn`, `disj` |
| `j_i : V_i ∖ r_i → M` an isometric embedding | ✓ `IsIsometricEmbedding`, on `(P i).str.regOpens`, which is `V_i ∖ r_i` (`GX.AdSBTZPiece.mem_regOpens_iff`) |
| no net that tends to a point of `r_i` has an image that converges in `M` | ⚠ weakened: sequences; equivalent |
| points of `r_i`, `r_k` have neighbourhoods with disjoint images | ✓ |
| two points of one `r_i` | ✓ no hypothesis needed: `V_i` is Hausdorff and embeds as an open set |
| « its singular lines are the `r_i` » | ⚠ reading: `IsSingularLine` of record asks for any connected part of the singular set, so the `r_i` are the maximal ones |
| « future / past BTZ-like » | ✓ the class of record (DEC-254) and the type of every link |

## SCOPE (disclosed)

* Not here: `Ω`, the face `F`, the rays `r(c)`, `r_-(c)`, the quotient by `π₁(S)`, and the proof of the two
  conditions of separation for them. The printed proof does not mention these conditions.
* `r_i = V_i ∩` line is open in its line: a ray is adjoined without its vertex.
* The first condition of separation is needed too [r], not formalized: for `M` the quotient by `γ₀` of
  one side of a null plane through `c̃`, a Misner extension, and `V` a neighbourhood of a point of `c` in
  `ℬ`, sequences that tend to `c` in `ℬ` converge in `M`.
* Nothing on the causal structure of `M̂` beyond `local_futures`; no second countability.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal
`Causal.CBG.FamilyGlueData` through `GX.BBS.KStructureFamilyGlue`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

universe u v w

/-! ## 1. Pieces glued over a base: `x ∼ y` when their images in `Z` agree -/

namespace OverBase

variable {K : Type w} {P : K → Type u} {Z : Type v} [∀ k, TopologicalSpace (P k)]
  [TopologicalSpace Z] {W : ∀ k, Opens (P k)} (f : ∀ k, W k → Z)

/-- Two points of the pieces are identified when they are equal, or when both are in the parts
`W k` and have the same image in the base `Z`. -/
def Rel (a b : Σ k, P k) : Prop :=
  a = b ∨ ∃ (ha : a.2 ∈ W a.1) (hb : b.2 ∈ W b.1), f a.1 ⟨a.2, ha⟩ = f b.1 ⟨b.2, hb⟩

variable {f}

omit [TopologicalSpace Z] in
theorem Rel.symm {a b : Σ k, P k} (h : Rel f a b) : Rel f b a := by
  rcases h with h | ⟨ha, hb, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨hb, ha, h.symm⟩

omit [TopologicalSpace Z] in
theorem Rel.trans {a b c : Σ k, P k} (h : Rel f a b) (h' : Rel f b c) : Rel f a c := by
  rcases h with rfl | ⟨ha, hb, h⟩
  · exact h'
  · rcases h' with rfl | ⟨hb', hc, h'⟩
    · exact Or.inr ⟨ha, hb, h⟩
    · exact Or.inr ⟨ha, hc, h.trans h'⟩

theorem Rel.eq (hf : ∀ k, IsOpenEmbedding (f k)) {k : K} {y y' : P k}
    (h : Rel f ⟨k, y⟩ ⟨k, y'⟩) : y = y' := by
  rcases h with h | ⟨ha, hb, h⟩
  · exact eq_of_heq (Sigma.mk.inj h).2
  · exact congrArg Subtype.val ((hf k).injective h)

omit [TopologicalSpace Z] in
theorem rel_iff_of_ne {i j : K} (hij : i ≠ j) {x : P i} {y : P j} :
    Rel f ⟨i, x⟩ ⟨j, y⟩ ↔ ∃ (hx : x ∈ W i) (hy : y ∈ W j), f i ⟨x, hx⟩ = f j ⟨y, hy⟩ :=
  ⟨fun h => h.resolve_left fun h => hij (congrArg Sigma.fst h), Or.inr⟩

/-- The part of `P i` glued to `P j`. -/
def U (hf : ∀ k, IsOpenEmbedding (f k)) (i j : K) : Opens (P i) :=
  ⟨{x | ∃ y : P j, Rel f ⟨i, x⟩ ⟨j, y⟩}, by
    by_cases hij : i = j
    · subst hij
      convert isOpen_univ
      exact eq_univ_of_forall fun x => ⟨x, Or.inl rfl⟩
    · have : {x : P i | ∃ y : P j, Rel f ⟨i, x⟩ ⟨j, y⟩} =
          Subtype.val '' (f i ⁻¹' range (f j)) := by
        ext x
        constructor
        · rintro ⟨y, h⟩
          obtain ⟨hx, hy, h⟩ := (rel_iff_of_ne hij).1 h
          exact ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, h.symm⟩, rfl⟩
        · rintro ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, h⟩, rfl⟩
          exact ⟨y, (rel_iff_of_ne hij).2 ⟨hx, hy, h.symm⟩⟩
      rw [this]
      exact (W i).isOpen.isOpenMap_subtype_val _
        ((hf j).isOpen_range.preimage (hf i).continuous)⟩

/-- The transition: the partner in `P j`. -/
def φ (hf : ∀ k, IsOpenEmbedding (f k)) (i j : K) (x : U hf i j) : P j := Classical.choose x.2

theorem rel_φ (hf : ∀ k, IsOpenEmbedding (f k)) {i j : K} (x : U hf i j) :
    Rel f ⟨i, x⟩ ⟨j, φ hf i j x⟩ := Classical.choose_spec x.2

theorem φ_eq (hf : ∀ k, IsOpenEmbedding (f k)) {i j : K} (x : U hf i j) {y : P j}
    (h : Rel f ⟨i, x⟩ ⟨j, y⟩) : φ hf i j x = y :=
  ((rel_φ hf x).symm.trans h).eq hf

theorem mem_W (hf : ∀ k, IsOpenEmbedding (f k)) {i j : K} (hij : i ≠ j) (x : U hf i j) :
    ∃ (hx : (x : P i) ∈ W i) (hy : φ hf i j x ∈ W j), f i ⟨x, hx⟩ = f j ⟨_, hy⟩ :=
  (rel_iff_of_ne hij).1 (rel_φ hf x)

/-- **The glue data over a base**: pieces `P k` with open parts `W k` and open embeddings
`f k : W k → Z`; a point of `P i` and a point of `P j`, `i ≠ j`, are glued when they have the same
image in `Z`. -/
def glueData (hf : ∀ k, IsOpenEmbedding (f k)) : Causal.CBG.FamilyGlueData K P where
  U := U hf
  φ := φ hf
  continuous_φ i j := by
    by_cases hij : i = j
    · subst hij
      have : φ hf i i = Subtype.val := funext fun x => φ_eq hf x (Or.inl rfl)
      rw [this]; exact continuous_subtype_val
    · have h1 : Continuous fun x : U hf i j => (⟨φ hf i j x, (mem_W hf hij x).2.1⟩ : W j) := by
        rw [(hf j).isInducing.continuous_iff]
        have : (f j ∘ fun x : U hf i j => (⟨φ hf i j x, (mem_W hf hij x).2.1⟩ : W j)) =
            f i ∘ fun x : U hf i j => (⟨x, (mem_W hf hij x).1⟩ : W i) :=
          funext fun x => (mem_W hf hij x).2.2.symm
        rw [this]
        exact (hf i).continuous.comp (continuous_subtype_val.subtype_mk _)
      exact continuous_subtype_val.comp h1
  φ_mem i j x := ⟨x, (rel_φ hf x).symm⟩
  U_self i := by
    ext x
    simp only [Opens.coe_top, mem_univ, iff_true]
    exact (show ∃ y : P i, Rel f ⟨i, x⟩ ⟨i, y⟩ from ⟨x, Or.inl rfl⟩)
  φ_self i x := φ_eq hf x (Or.inl rfl)
  cocycle i j k x h :=
    have hxz : Rel f ⟨i, x⟩ ⟨k, φ hf j k ⟨φ hf i j x, h⟩⟩ :=
      (rel_φ hf x).trans (rel_φ hf ⟨φ hf i j x, h⟩)
    ⟨⟨_, hxz⟩, (φ_eq hf (⟨x, ⟨_, hxz⟩⟩ : U hf i k) hxz).symm⟩

/-- Two points of the pieces have the same image in the glued space iff they are related. -/
theorem ι_eq_ι_iff (hf : ∀ k, IsOpenEmbedding (f k)) {i j : K} {x : P i} {y : P j} :
    (glueData hf).ι i x = (glueData hf).ι j y ↔ Rel f ⟨i, x⟩ ⟨j, y⟩ := by
  rw [(glueData hf).ι_eq_ι_iff]
  constructor
  · rintro ⟨h, rfl⟩
    exact rel_φ hf ⟨x, h⟩
  · exact fun h => ⟨⟨y, h⟩, φ_eq hf ⟨x, ⟨y, h⟩⟩ h⟩

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

open SingularChartStructure in
/-- Structures on the pieces for which the `f k` are embeddings of structures are compatible with
the glue data. -/
theorem isFamilyIso (hf : ∀ k, IsOpenEmbedding (f k)) {S : ∀ k, SingularChartStructure G X (P k)}
    {A : SingularChartStructure G X Z}
    (hS : ∀ k, Nonempty (W k) → ((S k).restrictOpens (W k)).IsIsoEmbedding A (f k)) :
    IsFamilyIso (glueData hf) S := by
  intro i j hne
  by_cases hij : i = j
  · subst hij
    have : (glueData hf).φ i i = Subtype.val := funext fun x => (glueData hf).φ_self i x
    rw [this]
    exact (S i).isIsoEmbedding_restrictOpens_val _
  · have hle : (glueData hf).U i j ≤ W i := fun x hx => (mem_W hf hij ⟨x, hx⟩).1
    obtain ⟨x₀⟩ := id hne
    haveI : Nonempty (W j) := ⟨⟨_, (mem_W hf hij x₀).2.1⟩⟩
    haveI : Nonempty (W i) := ⟨⟨_, hle x₀.2⟩⟩
    set k : (glueData hf).U i j → W j := fun x => ⟨φ hf i j x, (mem_W hf hij x).2.1⟩ with hk
    have hkφ : Subtype.val ∘ k = (glueData hf).φ i j := rfl
    have hko : IsOpenEmbedding k :=
      IsOpenEmbedding.of_comp k (W j).isOpen.isOpenEmbedding_subtypeVal
        (hkφ ▸ (glueData hf).isOpenEmbedding_φ i j)
    have hcomm : f j ∘ k = f i ∘ opensIncl hle := funext fun x => (mem_W hf hij x).2.2.symm
    have h1 : ((S i).restrictOpens ((glueData hf).U i j)).IsIsoEmbedding A (f j ∘ k) := by
      rw [hcomm]
      exact ((S i).isIsoEmbedding_opensIncl hle).comp (hS i inferInstance)
    exact ((hS j inferInstance).of_comp h1 hko).comp ((S j).isIsoEmbedding_restrictOpens_val _)

end OverBase

/-! ## 2. Adjoining the singular sets of pieces `N i` to a space `M` -/

namespace Adjoin

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {I : Type w} {M : Type u} [TopologicalSpace M] {N : I → Type u}
  [∀ i, TopologicalSpace (N i)]

variable (M N) in
/-- The pieces: `M` and the `N i`. -/
def Piece : Option I → Type u
  | none => M
  | some i => N i

instance instTopPiece : ∀ o, TopologicalSpace (Piece M N o)
  | none => inferInstanceAs (TopologicalSpace M)
  | some i => inferInstanceAs (TopologicalSpace (N i))

/-- The structures on the pieces. -/
def str (A : SingularChartStructure G X M) (B : ∀ i, SingularChartStructure G X (N i)) :
    ∀ o, SingularChartStructure G X (Piece M N o)
  | none => A
  | some i => B i

/-- The parts of the pieces that are glued: `M`, and the regular part of `N i`. -/
def dom (B : ∀ i, SingularChartStructure G X (N i)) : ∀ o, Opens (Piece M N o)
  | none => (⊤ : Opens M)
  | some i => (B i).regOpens

/-- The maps into `M`: the identity, and the `j i`. -/
def dev (B : ∀ i, SingularChartStructure G X (N i)) (j : ∀ i, (B i).regOpens → M) :
    ∀ o, dom (M := M) B o → M
  | none => fun x => (x.1 : M)
  | some i => j i

variable {A : SingularChartStructure G X M} {B : ∀ i, SingularChartStructure G X (N i)}
  {j : ∀ i, (B i).regOpens → M}
  (hj : ∀ i, ((B i).restrictOpens (B i).regOpens).IsIsoEmbedding A (j i))

include hj in
theorem isOpenEmbedding_dev : ∀ o, IsOpenEmbedding (dev B j o)
  | none => (⊤ : Opens M).isOpen.isOpenEmbedding_subtypeVal
  | some i => (hj i).isOpenEmbedding

include hj in
theorem isIsoEmbedding_dev : ∀ o, Nonempty (dom (M := M) B o) →
    ((str A B o).restrictOpens (dom B o)).IsIsoEmbedding A (dev B j o)
  | none => fun h =>
    haveI : Nonempty (⊤ : Opens M) := h
    A.isIsoEmbedding_restrictOpens_val ⊤
  | some i => fun _ => hj i

/-- **The space `M̂ = M ∪ ⋃ᵢ rᵢ`**: `M` and the `N i`, glued along the regular part of `N i` by
`j i`. -/
def Space : Type (max u w) := (OverBase.glueData (isOpenEmbedding_dev hj)).Glued

instance : TopologicalSpace (Space hj) :=
  inferInstanceAs (TopologicalSpace (Causal.CBG.FamilyGlueData.Glued _))

/-- **The structure on `M̂`.** -/
def glued : SingularChartStructure G X (Space hj) :=
  SingularChartStructure.familyGlue (str A B)
    (OverBase.isFamilyIso (isOpenEmbedding_dev hj) (isIsoEmbedding_dev hj))

/-- `M → M̂`. -/
def inM (x : M) : Space hj := (OverBase.glueData (isOpenEmbedding_dev hj)).ι none x

/-- `N i → M̂`. -/
def inN (i : I) (x : N i) : Space hj := (OverBase.glueData (isOpenEmbedding_dev hj)).ι (some i) x

theorem isOpenEmbedding_inM : IsOpenEmbedding (inM hj) :=
  (OverBase.glueData (isOpenEmbedding_dev hj)).isOpenEmbedding_ι none

theorem isOpenEmbedding_inN (i : I) : IsOpenEmbedding (inN hj i) :=
  (OverBase.glueData (isOpenEmbedding_dev hj)).isOpenEmbedding_ι (some i)

theorem isIsoEmbedding_inM [h : Nonempty M] : A.IsIsoEmbedding (glued hj) (inM hj) :=
  haveI : Nonempty (Piece M N none) := h
  SingularChartStructure.isIsoEmbedding_familyGlue_ι
    (OverBase.isFamilyIso (isOpenEmbedding_dev hj) (isIsoEmbedding_dev hj)) none

theorem isIsoEmbedding_inN (i : I) [h : Nonempty (N i)] :
    (B i).IsIsoEmbedding (glued hj) (inN hj i) :=
  haveI : Nonempty (Piece M N (some i)) := h
  SingularChartStructure.isIsoEmbedding_familyGlue_ι
    (OverBase.isFamilyIso (isOpenEmbedding_dev hj) (isIsoEmbedding_dev hj)) (some i)

/-- The gluing: a regular point of `N i` is its image in `M`. -/
theorem inN_eq_inM_iff {i : I} {x : N i} {y : M} :
    inN hj i x = inM hj y ↔ ∃ h : x ∈ (B i).regOpens, j i ⟨x, h⟩ = y := by
  refine (OverBase.ι_eq_ι_iff (isOpenEmbedding_dev hj)).trans
    ((OverBase.rel_iff_of_ne (by simp)).trans ?_)
  constructor
  · rintro ⟨hx, _, h⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, trivial, h⟩

theorem inN_eq_inN_iff {i k : I} (hik : i ≠ k) {x : N i} {y : N k} :
    inN hj i x = inN hj k y ↔ ∃ (h : x ∈ (B i).regOpens) (h' : y ∈ (B k).regOpens),
      j i ⟨x, h⟩ = j k ⟨y, h'⟩ :=
  (OverBase.ι_eq_ι_iff (isOpenEmbedding_dev hj)).trans
    (OverBase.rel_iff_of_ne fun h => hik (Option.some.inj h))

theorem inN_reg {i : I} (x : (B i).regOpens) : inN hj i x = inM hj (j i x) :=
  (inN_eq_inM_iff hj).2 ⟨x.2, rfl⟩

/-- Every point of `M̂` is a point of `M` or a singular point of an `N i`. -/
theorem exists_rep (z : Space hj) :
    (∃ y, inM hj y = z) ∨ ∃ i, ∃ x ∈ (B i).sing, inN hj i x = z := by
  obtain ⟨o, x, rfl⟩ := (OverBase.glueData (isOpenEmbedding_dev hj)).exists_ι z
  rcases o with _ | i
  · exact Or.inl ⟨x, rfl⟩
  · by_cases hx : x ∈ (B i).sing
    · exact Or.inr ⟨i, x, hx, rfl⟩
    · exact Or.inl ⟨j i ⟨x, hx⟩, (inN_reg hj ⟨x, hx⟩).symm⟩

theorem inM_mem_sing_iff (y : M) : inM hj y ∈ (glued hj).sing ↔ y ∈ A.sing :=
  SingularChartStructure.ι_mem_familyGlue_sing_iff
    (OverBase.isFamilyIso (isOpenEmbedding_dev hj) (isIsoEmbedding_dev hj)) none y

theorem inN_mem_sing_iff (i : I) (x : N i) : inN hj i x ∈ (glued hj).sing ↔ x ∈ (B i).sing :=
  SingularChartStructure.ι_mem_familyGlue_sing_iff
    (OverBase.isFamilyIso (isOpenEmbedding_dev hj) (isIsoEmbedding_dev hj)) (some i) x

theorem sing_eq : (glued hj).sing = inM hj '' A.sing ∪ ⋃ i, inN hj i '' (B i).sing := by
  ext z
  constructor
  · intro hz
    rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, hx, rfl⟩
    · exact Or.inl ⟨y, (inM_mem_sing_iff hj y).1 hz, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
  · rintro (⟨y, hy, rfl⟩ | h)
    · exact (inM_mem_sing_iff hj y).2 hy
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 h
      exact (inN_mem_sing_iff hj i x).2 hx

/-- The adjoined sets are pairwise disjoint. -/
theorem disjoint_images {i k : I} (hik : i ≠ k) :
    Disjoint (inN hj i '' (B i).sing) (inN hj k '' (B k).sing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, h⟩
  exact ((inN_eq_inN_iff hj hik).1 h.symm).1 hx

/-- **`M̂` is Hausdorff iff** `M` and the `N i` are, no net of regular points of `N i` that tends to a
singular point has an image that converges in `M`, and singular points of `N i` and `N k`, `i ≠ k`,
have neighbourhoods whose regular points have disjoint images. -/
theorem t2Space_iff : T2Space (Space hj) ↔ T2Space M ∧ (∀ i, T2Space (N i)) ∧
    (∀ i, ∀ x ∈ (B i).sing, ∀ y : M, ∀ F : Filter (B i).regOpens, F.NeBot →
      Tendsto (Subtype.val : (B i).regOpens → N i) F (𝓝 x) → ¬ Tendsto (j i) F (𝓝 y)) ∧
    ∀ i k, i ≠ k → ∀ x ∈ (B i).sing, ∀ y ∈ (B k).sing, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
      ∀ (a : (B i).regOpens) (b : (B k).regOpens), (a : N i) ∈ U → (b : N k) ∈ V →
        j i a ≠ j k b := by
  have eM := isOpenEmbedding_inM hj
  have eN := isOpenEmbedding_inN hj
  constructor
  · intro h
    refine ⟨eM.isEmbedding.t2Space, fun i => (eN i).isEmbedding.t2Space,
      fun i x hx y F hF h1 h2 => ?_, fun i k hik x hx y hy => ?_⟩
    · have h1' := ((eN i).continuous.tendsto x).comp h1
      have h2' := (eM.continuous.tendsto y).comp h2
      have e : inN hj i ∘ Subtype.val = inM hj ∘ j i := funext (inN_reg hj)
      rw [e] at h1'
      exact ((inN_eq_inM_iff hj).1 (tendsto_nhds_unique h1' h2')).1 hx
    · have hne : inN hj i x ≠ inN hj k y := fun h => ((inN_eq_inN_iff hj hik).1 h).1 hx
      obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation hne
      refine ⟨_, (eN i).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU), _,
        (eN k).continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hyV),
        fun a b ha hb hab => Set.disjoint_left.1 hd ha ?_⟩
      rw [inN_reg, hab, ← inN_reg]; exact hb
  · rintro ⟨hM, hN, h1, h2⟩
    -- images under the two open embeddings
    have key : ∀ z z' : Space hj, (∃ s ∈ 𝓝 z, ∃ t ∈ 𝓝 z', Disjoint s t) → Disjoint (𝓝 z) (𝓝 z') :=
      fun z z' ⟨s, hs, t, ht, hd⟩ => Filter.disjoint_iff.2 ⟨s, hs, t, ht, hd⟩
    have hMN : ∀ (y : M) (i : I), ∀ x ∈ (B i).sing, Disjoint (𝓝 (inM hj y)) (𝓝 (inN hj i x)) := by
      intro y i x hx
      have hbot : (comap (Subtype.val : (B i).regOpens → N i) (𝓝 x) ⊓ comap (j i) (𝓝 y)) = ⊥ := by
        by_contra hne
        exact h1 i x hx y _ (neBot_iff.2 hne) (tendsto_comap.mono_left inf_le_left)
          (tendsto_comap.mono_left inf_le_right)
      obtain ⟨s, ⟨U, hU, hUs⟩, t, ⟨V, hV, hVt⟩, hst⟩ :=
        Filter.disjoint_iff.1 (disjoint_iff.2 hbot)
      refine key _ _ ⟨_, eM.isOpenMap.image_mem_nhds hV, _, (eN i).isOpenMap.image_mem_nhds hU, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨y', hy', rfl⟩ ⟨x', hx', he⟩
      obtain ⟨hr, rfl⟩ := (inN_eq_inM_iff hj).1 he
      exact Set.disjoint_left.1 hst (hUs (a := ⟨x', hr⟩) hx') (hVt hy')
    rw [t2Space_iff_disjoint_nhds]
    intro z z' hzz'
    rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, hx, rfl⟩ <;>
      rcases exists_rep hj z' with ⟨y', rfl⟩ | ⟨k, x', hx', rfl⟩
    · rw [← eM.map_nhds_eq, ← eM.map_nhds_eq, disjoint_map eM.injective]
      exact disjoint_nhds_nhds.2 fun h => hzz' (congrArg _ h)
    · exact hMN y k x' hx'
    · exact (hMN y' i x hx).symm
    · by_cases hik : i = k
      · subst hik
        rw [← (eN i).map_nhds_eq, ← (eN i).map_nhds_eq, disjoint_map (eN i).injective]
        exact disjoint_nhds_nhds.2 fun h => hzz' (congrArg _ h)
      · obtain ⟨U, hU, V, hV, h⟩ := h2 i k hik x hx x' hx'
        refine key _ _ ⟨_, (eN i).isOpenMap.image_mem_nhds hU, _,
          (eN k).isOpenMap.image_mem_nhds hV, ?_⟩
        rw [Set.disjoint_left]
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
        obtain ⟨hb', ha', e⟩ := (inN_eq_inN_iff hj (Ne.symm hik)).1 he
        exact h ⟨a, ha'⟩ ⟨b, hb'⟩ ha hb e.symm

/-- **How to recognise `M̂`**: a space `Y` in which `M` (without singular point) and the `N i` embed
as structures, compatibly with the `j i`, which they cover, the singular sets of `N i` and `N k`
being disjoint in `Y`, is isomorphic to `M̂`, by an isomorphism that commutes with the embeddings. -/
theorem exists_homeomorph {Y : Type*} [TopologicalSpace Y] {T : SingularChartStructure G X Y}
    [Nonempty M] (hA : A.sing = ∅) {g : M → Y} (hg : A.IsIsoEmbedding T g) {h : ∀ i, N i → Y}
    (hh : ∀ i, (B i).IsIsoEmbedding T (h i)) (hgh : ∀ i (x : (B i).regOpens), h i x = g (j i x))
    (hcov : ∀ y, y ∈ range g ∨ ∃ i, y ∈ range (h i))
    (hdis : ∀ i k, i ≠ k → Disjoint (h i '' (B i).sing) (h k '' (B k).sing)) :
    ∃ F : Space hj ≃ₜ Y, (∀ x, F (inM hj x) = g x) ∧ (∀ i x, F (inN hj i x) = h i x) ∧
      (glued hj).IsIso T F.toOpenPartialHomeomorph := by
  classical
  set D := OverBase.glueData (isOpenEmbedding_dev hj) with hD
  let g' : ∀ o, Piece M N o → Y := fun o => match o with
    | none => g
    | some i => h i
  have hrel : ∀ o (x : dom (M := M) B o), g' o x = g (dev B j o x)
    | none, x => rfl
    | some i, x => hgh i x
  have hg' : ∀ o o' (x : D.U o o'), g' o' (D.φ o o' x) = g' o x := by
    intro o o' x
    have hr := OverBase.rel_φ (isOpenEmbedding_dev hj) x
    rcases hr with e | ⟨ha, hb, e⟩
    · have := congrArg (fun a : Σ o, Piece M N o => g' a.1 a.2) e
      exact this.symm
    · exact (hrel o' ⟨_, hb⟩).trans ((congrArg g e).symm.trans (hrel o ⟨_, ha⟩).symm)
  let F : Space hj → Y := D.desc g' hg'
  have FM : ∀ x, F (inM hj x) = g x := fun _ => rfl
  have FN : ∀ i x, F (inN hj i x) = h i x := fun _ _ => rfl
  have hFc : Continuous F := D.continuous_desc fun o => match o with
    | none => hg.isOpenEmbedding.continuous
    | some i => (hh i).isOpenEmbedding.continuous
  have hFinj : Function.Injective F := by
    have hMN : ∀ y i, ∀ x ∈ (B i).sing, g y ≠ h i x := fun y i x hx e => by
      have h1 := (hh i).mem_sing_iff x |>.2 hx
      rw [← e, hg.mem_sing_iff, hA] at h1
      exact h1
    intro z z' e
    rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, hx, rfl⟩ <;>
      rcases exists_rep hj z' with ⟨y', rfl⟩ | ⟨k, x', hx', rfl⟩
    · exact congrArg (inM hj) (hg.isOpenEmbedding.injective e)
    · exact absurd e (hMN _ _ _ hx')
    · exact absurd e.symm (hMN _ _ _ hx)
    · by_cases hik : i = k
      · subst hik
        exact congrArg (inN hj i) ((hh i).isOpenEmbedding.injective e)
      · exact absurd e (Set.disjoint_iff_forall_ne.1 (hdis i k hik) ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩)
  have hFsurj : Function.Surjective F := by
    intro y
    rcases hcov y with ⟨x, rfl⟩ | ⟨i, x, rfl⟩
    · exact ⟨inM hj x, rfl⟩
    · exact ⟨inN hj i x, rfl⟩
  have hFo : IsOpenMap F := by
    rw [isOpenMap_iff_nhds_le]
    intro z
    rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, hx, rfl⟩
    · rw [← (isOpenEmbedding_inM hj).map_nhds_eq, Filter.map_map]
      exact (hg.isOpenEmbedding.map_nhds_eq y).ge
    · rw [← (isOpenEmbedding_inN hj i).map_nhds_eq, Filter.map_map]
      exact ((hh i).isOpenEmbedding.map_nhds_eq x).ge
  let E : Space hj ≃ₜ Y := (Equiv.ofBijective F ⟨hFinj, hFsurj⟩).toHomeomorphOfContinuousOpen hFc hFo
  refine ⟨E, FM, FN, fun z _ => ?_, fun z _ hz e he hze e' he' hze' => ?_⟩
  · rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, hx, rfl⟩
    · exact (hg.mem_sing_iff y).trans (inM_mem_sing_iff hj y).symm
    · exact ((hh i).mem_sing_iff x).trans (inN_mem_sing_iff hj i x).symm
  · rcases exists_rep hj z with ⟨y, rfl⟩ | ⟨i, x, hx, rfl⟩
    · exact (isIsoEmbedding_inM hj).exists_smul_eq_of_comp (f := F) hg hz he hze he' hze'
    · exact absurd ((inN_mem_sing_iff hj i x).2 hx) hz

end Adjoin

/-! ## 3. Pieces of `ℬ` that meet one of its two lines -/

/-- **A piece of `ℬ_ζ` along one of its lines**: an open `V` of the singular AdS spacetime
`ℬ = GX.AdSBTZSpace φ₁ ζ`, `ζ > 0`, that meets one of the two lines (the future line `c₊` if
`fut = true`, the past line `c` if `fut = false`) in a connected non-empty set `r`, and does not meet
the other line. -/
structure AdSBTZPiece where
  /-- the position of the fundamental domain -/
  φ₁ : ℝ
  /-- the translation length -/
  ζ : ℝ
  hζ : 0 < ζ
  /-- the open set `V` of `ℬ` -/
  V : Opens (AdSBTZSpace φ₁ ζ)
  /-- is it the future line that `V` meets? -/
  fut : Bool
  conn : IsConnected ((V : Set (AdSBTZSpace φ₁ ζ)) ∩
    bif fut then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ)
  disj : Disjoint (V : Set (AdSBTZSpace φ₁ ζ))
    (bif fut then AdSBTZSpace.pastLine φ₁ ζ else AdSBTZSpace.futureLine φ₁ ζ)

namespace AdSBTZPiece

variable (P : AdSBTZPiece)

/-- The sign of the line in `GX.adsBTZLine`: `1` for `c`, `−1` for `c₊`. -/
def sgn : ℝ := bif P.fut then -1 else 1

theorem sgn_eq : P.sgn = 1 ∨ P.sgn = -1 := by
  unfold sgn; cases P.fut <;> simp

/-- The line of `ℬ` that `V` meets. -/
def line : Set (AdSBTZSpace P.φ₁ P.ζ) :=
  bif P.fut then AdSBTZSpace.futureLine P.φ₁ P.ζ else AdSBTZSpace.pastLine P.φ₁ P.ζ

/-- The type of the line: `btzFuture` for `c₊`, `btzPast` for `c`. -/
def lineType : LinkType := bif P.fut then .btzFuture else .btzPast

theorem line_eq : P.line = adsBTZLine P.φ₁ P.ζ P.sgn := by
  unfold line sgn adsBTZLine
  cases P.fut
  · simp
  · simp only [cond_true]; rw [if_neg (by norm_num)]

theorem lineType_eq : P.lineType = adsBTZLineType P.sgn := by
  unfold lineType sgn adsBTZLineType
  cases P.fut
  · simp
  · simp only [cond_true]; rw [if_neg (by norm_num)]

/-- The singular AdS structure of `V`, the restriction of that of `ℬ`. -/
def str : SingularKStructure (-1) P.V :=
  (adsBTZSpaceStructure P.φ₁ P.hζ).restrictOpens P.V

/-- **`r`**, the part of the line in `V`. -/
def r : Set P.V := Subtype.val ⁻¹' P.line

theorem str_sing : P.str.sing = P.r := by
  ext x
  have h := Set.disjoint_left.1 P.disj x.2
  show (x : AdSBTZSpace P.φ₁ P.ζ) ∈ (adsBTZSpaceStructure P.φ₁ P.hζ).sing ↔
    (x : AdSBTZSpace P.φ₁ P.ζ) ∈ P.line
  rw [adsBTZSpaceStructure, adsBTZSpaceStructureOf_sing]
  unfold line
  revert h
  cases P.fut
  · simp only [cond_false]; exact fun h => or_iff_left h
  · simp only [cond_true]; exact fun h => or_iff_right h

/-- The regular part of `V` is `V ∖ r`. -/
theorem mem_regOpens_iff (x : P.V) : x ∈ P.str.regOpens ↔ (x : AdSBTZSpace P.φ₁ P.ζ) ∉ P.line := by
  show x ∉ P.str.sing ↔ _
  rw [str_sing]; exact Iff.rfl

theorem isConnected_r : IsConnected P.r := by
  have h : IsConnected ((P.V : Set (AdSBTZSpace P.φ₁ P.ζ)) ∩ P.line) := P.conn
  have e : (Subtype.val : P.V → AdSBTZSpace P.φ₁ P.ζ) '' P.r =
      (P.V : Set (AdSBTZSpace P.φ₁ P.ζ)) ∩ P.line := by
    rw [r]; exact Subtype.image_preimage_coe (P.V : Set (AdSBTZSpace P.φ₁ P.ζ)) P.line
  rw [← e] at h
  refine ⟨h.nonempty.of_image, ?_⟩
  exact (P.V.isOpen.isOpenEmbedding_subtypeVal.isInducing.isPreconnected_image).1 h.isPreconnected

instance instNonemptyV : Nonempty P.V := ⟨P.isConnected_r.nonempty.some⟩

theorem isTopologicalManifold : IsTopologicalManifold 3 P.V :=
  (isTopologicalManifold_adsBTZSpace P.φ₁ P.hζ).restrictOpens P.V

/-- Every point of `r` has a link of the type of the line, in `V`. -/
theorem exists_isSingLinePointVia {x : P.V} (hx : x ∈ P.r) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      P.str.IsSingLinePointVia x Δ ∧ C.linkType = P.lineType := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isBTZLine P.sgn_eq P.hζ
  refine ⟨L, inferInstance, C, Δ, SingularChartStructure.IsSingLinePointVia.restrictOpens
    (h.isSingLinePointVia P.φ₁ (half_pos P.hζ) (by linarith [P.hζ]) (P.line_eq ▸ hx)), ?_⟩
  rw [P.lineType_eq]
  exact GammaLinkCircle.hasType_iff.1 h.type

/-- `V ∖ r` is not empty. -/
theorem nonempty_regOpens : Nonempty P.str.regOpens := by
  by_contra hne
  have hall : P.str.sing = univ := eq_univ_of_forall fun x => by
    by_contra hx
    exact hne ⟨⟨x, hx⟩⟩
  have h := SingularChartStructure.interior_sing_eq_empty_of_forall_isSingLinePoint (A := P.str)
    fun x hx => by
      obtain ⟨L, _, C, Δ, h, -⟩ := P.exists_isSingLinePointVia (P.str_sing ▸ hx)
      exact ⟨hx, L, inferInstance, C, Δ, h⟩
  rw [hall, interior_univ] at h
  exact (univ_nonempty (α := P.V)).ne_empty h

theorem antiClass_lineType : P.lineType.antiClass = {P.lineType} := by
  rw [lineType_eq]; exact antiClass_adsBTZLineType _

end AdSBTZPiece

/-! ## 4. Tools: links through embeddings, first countability, universe lift -/

namespace SingularChartStructure

/-- A link is carried by an embedding of structures. -/
theorem IsIsoEmbedding.isSingLinePointVia {κ : ℝ} {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] {B : SingularKStructure κ N} {A : SingularKStructure κ M} {f : N → M}
    (hf : B.IsIsoEmbedding A f) {x : N} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {Δ : C.DevData} (h : B.IsSingLinePointVia x Δ) : A.IsSingLinePointVia (f x) Δ := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := hf
  obtain ⟨φ, hx, hO, hφ⟩ := h
  have hxs : x ∈ ψ.source := hs ▸ mem_univ x
  refine ⟨ψ.symm.trans φ, ?_, ?_, hψ.symm.trans hφ⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ψ.map_source hxs, by rw [mem_preimage, ψ.left_inv hxs]; exact hx⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ψ.left_inv hxs]; exact hO

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {N : Type v} [TopologicalSpace N]

/-- The structure on the copy of `N` in a larger universe. -/
def ulift (B : SingularChartStructure G X N) : SingularChartStructure G X (ULift.{u} N) :=
  B.carry Homeomorph.ulift.symm.toOpenPartialHomeomorph

theorem mem_ulift_sing (B : SingularChartStructure G X N) (x : ULift.{u} N) :
    x ∈ (ulift.{u} B).sing ↔ x.down ∈ B.sing :=
  (B.isIso_carry Homeomorph.ulift.symm.toOpenPartialHomeomorph).1 x.down trivial

theorem isIsoEmbedding_up (B : SingularChartStructure G X N) :
    B.IsIsoEmbedding (ulift.{u} B) ULift.up :=
  ⟨Homeomorph.ulift.symm.toOpenPartialHomeomorph, rfl, rfl, B.isIso_carry _⟩

theorem isIsoEmbedding_down (B : SingularChartStructure G X N) :
    (ulift.{u} B).IsIsoEmbedding B ULift.down :=
  ⟨Homeomorph.ulift.symm.toOpenPartialHomeomorph.symm, rfl, rfl, (B.isIso_carry _).symm⟩

/-- An embedding of the regular part, read on the copy of `N`. -/
theorem isIsoEmbedding_ulift_reg {M : Type*} [TopologicalSpace M] {B : SingularChartStructure G X N}
    {A : SingularChartStructure G X M} {j : B.regOpens → M}
    (hj : (B.restrictOpens B.regOpens).IsIsoEmbedding A j) [hne : Nonempty B.regOpens] :
    ((ulift.{u} B).restrictOpens (ulift.{u} B).regOpens).IsIsoEmbedding A
      fun x => j ⟨x.1.down, fun h => x.2 ((mem_ulift_sing B _).2 h)⟩ := by
  haveI : Nonempty (ulift.{u} B).regOpens :=
    ⟨⟨ULift.up hne.some.1, fun h => hne.some.2 ((mem_ulift_sing B _).1 h)⟩⟩
  set k : (ulift.{u} B).regOpens → B.regOpens :=
    fun x => ⟨x.1.down, fun h => x.2 ((mem_ulift_sing B _).2 h)⟩ with hk
  have h1 : ((ulift.{u} B).restrictOpens (ulift.{u} B).regOpens).IsIsoEmbedding B
      (Subtype.val ∘ k) :=
    ((ulift.{u} B).isIsoEmbedding_restrictOpens_val _).comp (isIsoEmbedding_down B)
  have hko : IsOpenEmbedding k :=
    IsOpenEmbedding.of_comp k B.regOpens.isOpen.isOpenEmbedding_subtypeVal h1.isOpenEmbedding
  exact ((B.isIsoEmbedding_restrictOpens_val _).of_comp h1 hko).comp hj

end SingularChartStructure

/-- A topological manifold is first countable. -/
theorem IsTopologicalManifold.firstCountableTopology {n : ℕ} {M : Type*} [TopologicalSpace M]
    (h : IsTopologicalManifold n M) : FirstCountableTopology M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨e, hx⟩ := h.exists_chart x
  rw [← e.symm_map_nhds_eq hx]
  infer_instance

/-- A chart of an open piece, a topological manifold, gives a chart of the whole space. -/
theorem IsTopologicalManifold.exists_chart_of_isOpenEmbedding {n : ℕ} {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (h : IsTopologicalManifold n N) {f : N → M}
    (hf : IsOpenEmbedding f) (x : N) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), f x ∈ e.source := by
  obtain ⟨e, hx⟩ := h.exists_chart x
  haveI : Nonempty N := ⟨x⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  have hxs : x ∈ (hf.toOpenPartialHomeomorph f).source := trivial
  exact ⟨(hf.toOpenPartialHomeomorph f).map_source hxs, by
    rw [mem_preimage, show f x = hf.toOpenPartialHomeomorph f x from rfl,
      OpenPartialHomeomorph.left_inv _ hxs]; exact hx⟩

/-! ## 5. The statement -/

/-- **The data of the last display of the proof of `bbsprop:pp`**: a (Hausdorff) AdS spacetime `M`
without singular point, and for every `i ∈ I` a piece `V_i` of a `ℬ_{ζ_i}` that meets one of its lines
in `r_i`, with an isometric embedding `j_i : V_i ∖ r_i → M`. -/
structure AdjoinLinesData (I : Type w) (M : Type u) [TopologicalSpace M] where
  /-- the AdS structure of `M` -/
  A : SingularKStructure (-1) M
  spacetime : IsSingularAdSSpacetime M A
  sing_eq : A.sing = ∅
  /-- the pieces `V_i` -/
  P : I → AdSBTZPiece
  /-- the embeddings `j_i`, on `V_i ∖ r_i` (`GX.AdSBTZPiece.mem_regOpens_iff`) -/
  j : ∀ i, (P i).str.regOpens → M
  isom : ∀ i, ((P i).str.restrictOpens (P i).str.regOpens).IsIsometricEmbedding A (j i)

namespace AdjoinLinesData

variable {I : Type w} {M : Type u} [TopologicalSpace M] (D : AdjoinLinesData I M)

/-- **The two conditions of separation**: no sequence of `V_i ∖ r_i` that tends to a point of `r_i`
has an image that converges in `M`; two points of `r_i` and `r_k`, `i ≠ k`, have neighbourhoods in
`V_i`, `V_k` whose images in `M` are disjoint. -/
def IsSeparated : Prop :=
  (∀ i, ∀ x ∈ (D.P i).r, ∀ y : M, ∀ s : ℕ → (D.P i).str.regOpens,
    Tendsto (fun n => (s n : (D.P i).V)) atTop (𝓝 x) →
      ¬ Tendsto (fun n => D.j i (s n)) atTop (𝓝 y)) ∧
  ∀ i k, i ≠ k → ∀ x ∈ (D.P i).r, ∀ y ∈ (D.P k).r, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
    ∀ (a : (D.P i).str.regOpens) (b : (D.P k).str.regOpens),
      (a : (D.P i).V) ∈ U → (b : (D.P k).V) ∈ V → D.j i a ≠ D.j k b

include D in
theorem t2Space : T2Space M := D.spacetime.1.t2Space

theorem sing_piece (i : I) : (D.P i).str.sing = (D.P i).r := (D.P i).str_sing

/-! ### 5.1. The space, its structure and the two embeddings -/

/-- `V_i` in the universe of `M`. -/
abbrev Lift (i : I) : Type u := ULift.{u} (D.P i).V

/-- The structure of `V_i`, on this copy. -/
abbrev liftStr (i : I) : SingularKStructure (-1) (D.Lift i) :=
  SingularChartStructure.ulift.{u} (D.P i).str

/-- `j_i`, on this copy. -/
def liftJ (i : I) : (D.liftStr i).regOpens → M := fun x =>
  D.j i ⟨x.1.down, fun h => x.2 ((SingularChartStructure.mem_ulift_sing _ _).2 h)⟩

theorem isom_lift (i : I) :
    ((D.liftStr i).restrictOpens (D.liftStr i).regOpens).IsIsoEmbedding D.A (D.liftJ i) :=
  haveI := (D.P i).nonempty_regOpens
  SingularChartStructure.isIsoEmbedding_ulift_reg (D.isom i)

/-- **`M̂ = M ∪ ⋃ᵢ rᵢ`**: `M` and the `V_i`, glued along `V_i ∖ r_i` by `j_i`. -/
def Space : Type (max u w) := Adjoin.Space D.isom_lift

instance : TopologicalSpace D.Space := inferInstanceAs (TopologicalSpace (Adjoin.Space _))

/-- **The singular AdS structure of `M̂`.** -/
def str : SingularKStructure (-1) D.Space := Adjoin.glued D.isom_lift

/-- `M → M̂`. -/
def inM : M → D.Space := Adjoin.inM D.isom_lift

/-- `V_i → M̂`. -/
def inV (i : I) (x : (D.P i).V) : D.Space := Adjoin.inN D.isom_lift i (ULift.up x)

/-- The line `r_i`, in `M̂`. -/
def line (i : I) : Set D.Space := D.inV i '' (D.P i).r

theorem isIsoEmbedding_inM [Nonempty M] : D.A.IsIsoEmbedding D.str D.inM :=
  Adjoin.isIsoEmbedding_inM D.isom_lift

theorem isIsoEmbedding_inV (i : I) : (D.P i).str.IsIsoEmbedding D.str (D.inV i) :=
  (SingularChartStructure.isIsoEmbedding_up _).comp (Adjoin.isIsoEmbedding_inN D.isom_lift i)

theorem inV_eq_inM_iff {i : I} {x : (D.P i).V} {y : M} :
    D.inV i x = D.inM y ↔ ∃ h : x ∈ (D.P i).str.regOpens, D.j i ⟨x, h⟩ = y := by
  refine (Adjoin.inN_eq_inM_iff D.isom_lift).trans ⟨fun ⟨h, e⟩ => ⟨fun h' => h ?_, e⟩,
    fun ⟨h, e⟩ => ⟨fun h' => h ?_, e⟩⟩
  · exact (SingularChartStructure.mem_ulift_sing _ _).2 h'
  · exact (SingularChartStructure.mem_ulift_sing _ _).1 h'

theorem inV_reg (i : I) (x : (D.P i).str.regOpens) : D.inV i x = D.inM (D.j i x) :=
  D.inV_eq_inM_iff.2 ⟨x.2, rfl⟩

theorem exists_rep (z : D.Space) : (∃ y, D.inM y = z) ∨ ∃ i, z ∈ D.line i := by
  rcases Adjoin.exists_rep D.isom_lift z with h | ⟨i, x, hx, rfl⟩
  · exact Or.inl h
  · refine Or.inr ⟨i, x.down, ?_, rfl⟩
    rw [← sing_piece]; exact (SingularChartStructure.mem_ulift_sing _ _).1 hx

/-- **The singular set of `M̂` is `⋃ᵢ rᵢ`.** -/
theorem str_sing : D.str.sing = ⋃ i, D.line i := by
  ext z
  constructor
  · intro hz
    rcases D.exists_rep z with ⟨y, rfl⟩ | h
    · have h := (Adjoin.inM_mem_sing_iff D.isom_lift y).1 hz
      rw [D.sing_eq] at h
      exact absurd h (notMem_empty _)
    · exact mem_iUnion.2 h
  · intro hz
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hz
    rw [← sing_piece] at hx
    exact ((D.isIsoEmbedding_inV i).mem_sing_iff x).2 hx

/-- **The regular part of `M̂` is `M`.** -/
theorem range_inM : range D.inM = D.str.singᶜ := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩ h
    have h := (Adjoin.inM_mem_sing_iff D.isom_lift y).1 h
    rw [D.sing_eq] at h
    exact h
  · intro hz
    rcases D.exists_rep z with h | h
    · exact h
    · exact absurd (D.str_sing ▸ mem_iUnion.2 h) hz

theorem disjoint_line {i k : I} (hik : i ≠ k) : Disjoint (D.line i) (D.line k) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, h⟩
  rw [← sing_piece] at hx
  exact ((Adjoin.inN_eq_inN_iff D.isom_lift hik).1 h.symm).1
    ((SingularChartStructure.mem_ulift_sing _ _).2 hx)

/-! ### 5.2. Separation -/

/-- For nets instead of sequences: the first condition of `IsSeparated` is « no net ». -/
theorem isSeparated_iff_filter : D.IsSeparated ↔
    (∀ i, ∀ x ∈ (D.P i).r, ∀ y : M, ∀ F : Filter (D.P i).str.regOpens, F.NeBot →
      Tendsto (Subtype.val : (D.P i).str.regOpens → (D.P i).V) F (𝓝 x) →
        ¬ Tendsto (D.j i) F (𝓝 y)) ∧
    ∀ i k, i ≠ k → ∀ x ∈ (D.P i).r, ∀ y ∈ (D.P k).r, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
      ∀ (a : (D.P i).str.regOpens) (b : (D.P k).str.regOpens),
        (a : (D.P i).V) ∈ U → (b : (D.P k).V) ∈ V → D.j i a ≠ D.j k b := by
  haveI := D.spacetime.1.firstCountableTopology
  refine and_congr_left' ⟨fun h i x hx y F hF h1 h2 => ?_, fun h i x hx y s h1 h2 => ?_⟩
  · haveI := (D.P i).isTopologicalManifold.firstCountableTopology
    set F' := comap (Subtype.val : (D.P i).str.regOpens → (D.P i).V) (𝓝 x) ⊓ comap (D.j i) (𝓝 y)
    haveI : F'.NeBot := hF.mono (le_inf (tendsto_iff_comap.1 h1) (tendsto_iff_comap.1 h2))
    obtain ⟨s, hs⟩ := F'.exists_seq_tendsto
    exact h i x hx y s (tendsto_comap_iff.1 (hs.mono_right inf_le_left))
      (tendsto_comap_iff.1 (hs.mono_right inf_le_right))
  · exact h i x hx y (map s atTop) inferInstance h1 h2

/-- **`M̂` is Hausdorff iff the two conditions of separation hold.** -/
theorem t2Space_iff : T2Space D.Space ↔ D.IsSeparated := by
  rw [isSeparated_iff_filter]
  refine (Adjoin.t2Space_iff D.isom_lift).trans ?_
  have hN : ∀ i, T2Space (D.Lift i) := fun i =>
    haveI := (D.P i).isTopologicalManifold.t2Space
    Homeomorph.ulift.symm.t2Space
  have hr : ∀ i (x : D.Lift i), x ∈ (D.liftStr i).sing ↔ x.down ∈ (D.P i).r := fun i x => by
    rw [← sing_piece]; exact SingularChartStructure.mem_ulift_sing _ _
  let e : ∀ i, (D.P i).str.regOpens → (D.liftStr i).regOpens := fun i a =>
    ⟨ULift.up a.1, fun h => a.2 ((SingularChartStructure.mem_ulift_sing _ _).1 h)⟩
  let e' : ∀ i, (D.liftStr i).regOpens → (D.P i).str.regOpens := fun i a =>
    ⟨a.1.down, fun h => a.2 ((SingularChartStructure.mem_ulift_sing _ _).2 h)⟩
  have hup : ∀ i, Continuous (ULift.up : (D.P i).V → D.Lift i) := fun i => continuous_uliftUp
  have hdn : ∀ i, Continuous (ULift.down : D.Lift i → (D.P i).V) := fun i => continuous_uliftDown
  constructor
  · rintro ⟨-, -, h1, h2⟩
    refine ⟨fun i x hx y F hF hF1 hF2 => ?_, fun i k hik x hx y hy => ?_⟩
    · exact h1 i (ULift.up x) ((hr i _).2 hx) y (map (e i) F) inferInstance
        (((hup i).tendsto x).comp hF1) hF2
    · obtain ⟨U, hU, V, hV, h⟩ := h2 i k hik (ULift.up x) ((hr i _).2 hx) (ULift.up y) ((hr k _).2 hy)
      exact ⟨_, (hup i).continuousAt.preimage_mem_nhds hU, _,
        (hup k).continuousAt.preimage_mem_nhds hV, fun a b ha hb => h (e i a) (e k b) ha hb⟩
  · rintro ⟨h1, h2⟩
    refine ⟨D.t2Space, hN, fun i x hx y F hF hF1 hF2 => ?_, fun i k hik x hx y hy => ?_⟩
    · exact h1 i x.down ((hr i _).1 hx) y (map (e' i) F) inferInstance
        (((hdn i).tendsto x).comp hF1) hF2
    · obtain ⟨U, hU, V, hV, h⟩ := h2 i k hik _ ((hr i _).1 hx) _ ((hr k _).1 hy)
      exact ⟨_, (hdn i).continuousAt.preimage_mem_nhds hU, _,
        (hdn k).continuousAt.preimage_mem_nhds hV, fun a b ha hb => h (e' i a) (e' k b) ha hb⟩

/-! ### 5.3. Lines, types, no interaction -/

/-- Every point of `r_i` has a link of the type of the line. -/
theorem exists_isSingLinePointVia {i : I} {z : D.Space} (hz : z ∈ D.line i) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      D.str.IsSingLinePointVia z Δ ∧ C.linkType = (D.P i).lineType := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨L, _, C, Δ, h, ht⟩ := (D.P i).exists_isSingLinePointVia hx
  exact ⟨L, inferInstance, C, Δ, (D.isIsoEmbedding_inV i).isSingLinePointVia h, ht⟩

theorem isSingLinePoint {z : D.Space} (hz : z ∈ D.str.sing) : D.str.IsSingLinePoint z := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (D.str_sing ▸ hz)
  obtain ⟨L, _, C, Δ, h, -⟩ := D.exists_isSingLinePointVia hi
  exact ⟨hz, L, inferInstance, C, Δ, h⟩

/-- **No interaction.** -/
theorem noInteraction (z : D.Space) : ¬ D.str.IsInteraction z := by
  rw [SingularChartStructure.isInteraction_iff]
  exact fun ⟨hz, h⟩ => h (D.isSingLinePoint hz)

/-- **Every `r_i` is a singular line of `M̂`.** -/
theorem isSingularLine_line (i : I) : D.str.IsSingularLine (D.line i) := by
  have hs : D.line i ⊆ D.str.sing := D.str_sing ▸ subset_iUnion D.line i
  exact ⟨(D.P i).isConnected_r.image _ (D.isIsoEmbedding_inV i).isOpenEmbedding.continuous.continuousOn,
    hs, fun z hz => D.isSingLinePoint (hs hz)⟩

/-- **The singular lines of `M̂` are the `r_i` and their connected parts.** -/
theorem isSingularLine_iff {ℓ : Set D.Space} :
    D.str.IsSingularLine ℓ ↔ IsConnected ℓ ∧ ∃ i, ℓ ⊆ D.line i := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    obtain ⟨z, hz⟩ := h.1.nonempty
    obtain ⟨i, hi⟩ := mem_iUnion.1 (D.str_sing ▸ h.2.1 hz)
    refine ⟨i, fun z' hz' => ?_⟩
    -- the ranges of the `V_k` are open and cut the singular set in the `r_k`
    have hO : ∀ k, IsOpen (range (D.inV k)) := fun k =>
      (D.isIsoEmbedding_inV k).isOpenEmbedding.isOpen_range
    have hcut : ∀ k, ∀ z ∈ D.str.sing, z ∈ range (D.inV k) → z ∈ D.line k := by
      rintro k _ hz ⟨x, rfl⟩
      exact ⟨x, sing_piece D k ▸ ((D.isIsoEmbedding_inV k).mem_sing_iff x).1 hz, rfl⟩
    have hsub : ∀ k, D.line k ⊆ range (D.inV k) := fun k => image_subset_range _ _
    by_contra hz'i
    obtain ⟨k, hk⟩ := mem_iUnion.1 (D.str_sing ▸ h.2.1 hz')
    obtain ⟨t, ht, h1, h2⟩ := h.1.isPreconnected (range (D.inV i))
      (⋃ k ∈ {k | k ≠ i}, range (D.inV k)) (hO i) (isOpen_biUnion fun k _ => hO k)
      (fun t ht => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (D.str_sing ▸ h.2.1 ht)
        by_cases hki : k = i
        · exact Or.inl (hki ▸ hsub k hk)
        · exact Or.inr (mem_iUnion₂.2 ⟨k, hki, hsub k hk⟩))
      ⟨z, hz, hsub i hi⟩
      ⟨z', hz', mem_iUnion₂.2 ⟨k, fun e => hz'i (e ▸ hk), hsub k hk⟩⟩
    obtain ⟨k, hki, hk⟩ := mem_iUnion₂.1 h2
    exact Set.disjoint_left.1 (D.disjoint_line hki) (hcut k t (h.2.1 ht) hk)
      (hcut i t (h.2.1 ht) h1)
  · rintro ⟨hc, i, hi⟩
    exact ⟨hc, hi.trans (D.isSingularLine_line i).2.1,
      fun z hz => (D.isSingularLine_line i).2.2 z (hi hz)⟩

/-- **The type of the points of `r_i`**: the class of record is `{btzFuture}` if `V_i` meets the
future line of `ℬ`, `{btzPast}` if it meets the past line. -/
theorem hasLineClass {i : I} {z : D.Space} (hz : z ∈ D.line i) :
    D.str.HasLineClass z {(D.P i).lineType} := by
  obtain ⟨L, _, C, Δ, h, ht⟩ := D.exists_isSingLinePointVia hz
  exact ⟨L, inferInstance, C, Δ, h, by rw [ht, AdSBTZPiece.antiClass_lineType]⟩

/-- Every link of a point of `r_i` has that type. -/
theorem linkType_eq {i : I} {z : D.Space} (hz : z ∈ D.line i) {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : D.str.IsSingLinePointVia z Δ) :
    C.linkType = (D.P i).lineType := by
  have h1 := (D.hasLineClass hz).unique ⟨L, inferInstance, C, Δ, h, rfl⟩
  have h2 := C.linkType.mem_antiClass_self
  rw [← h1] at h2
  exact h2

/-- **Near a point of a future line there is no future, near a point of a past line no past**: in
arbitrarily small open neighbourhoods. -/
theorem local_futures {i : I} {z : D.Space} (hz : z ∈ D.line i) {N : Set D.Space} (hN : N ∈ 𝓝 z) :
    ∃ U ⊆ N, IsOpen U ∧ z ∈ U ∧
      ((D.P i).fut = true → D.str.FutIn (KLt (-1)) U z = ∅ ∧
        IsConnected (D.str.PastIn (KLt (-1)) U z)) ∧
      ((D.P i).fut = false → D.str.PastIn (KLt (-1)) U z = ∅ ∧
        IsConnected (D.str.FutIn (KLt (-1)) U z)) := by
  obtain ⟨L, _, C, Δ, ⟨φ, hxφ, hO, hφ⟩, ht⟩ := D.exists_isSingLinePointVia hz
  obtain ⟨ε₀, -, -, hb, hall⟩ := SingularChartStructure.bbsprop_classising_ball hxφ hO hφ
    (GammaLinkCircle.hasType_iff.2 ht)
  obtain ⟨ε, hε, hεε, hsub⟩ := hb N hN
  obtain ⟨hU, hxU, -, -, -, -, hF, hP, -⟩ := hall ε hε hεε
  refine ⟨_, hsub, hU, hxU, fun h => hF (Or.inl ?_), fun h => hP (Or.inl ?_)⟩
  · rw [AdSBTZPiece.lineType, h]; rfl
  · rw [AdSBTZPiece.lineType, h]; rfl

/-! ### 5.4. A singular AdS spacetime -/

theorem isSingularKSpacetimeCentred (h : D.IsSeparated) :
    IsSingularKSpacetimeCentred (-1) D.Space D.str := by
  refine ⟨⟨D.t2Space_iff.2 h, fun z => ?_⟩, fun z hz => ?_⟩
  · rcases D.exists_rep z with ⟨y, rfl⟩ | ⟨i, x, -, rfl⟩
    · exact D.spacetime.1.exists_chart_of_isOpenEmbedding (Adjoin.isOpenEmbedding_inM D.isom_lift) y
    · exact (D.P i).isTopologicalManifold.exists_chart_of_isOpenEmbedding
        (D.isIsoEmbedding_inV i).isOpenEmbedding x
  · obtain ⟨-, L, _, C, Δ, φ, h1, h2, h3⟩ := D.isSingLinePoint hz
    exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, φ, h1, h2, h3⟩

/-- `M` is dense in `M̂`. -/
theorem dense_range_inM : Dense (range D.inM) := by
  rw [range_inM, ← interior_eq_empty_iff_dense_compl]
  exact SingularChartStructure.interior_sing_eq_empty_of_forall_isSingLinePoint
    fun z hz => D.isSingLinePoint hz

/-- **BBS § 7.3, the last display of the proof of `bbsprop:pp`, for any family of lines**
(`colI_v1.tex` l.3287–3293). `M` is a Hausdorff AdS spacetime without singular point; for every
`i ∈ I`, `V_i` is an open set of `ℬ_{ζ_i}`, `ζ_i > 0`, that meets one of its two lines in a connected
non-empty `r_i` and not the other, and `j_i : V_i ∖ r_i → M` an isometric embedding; the two
conditions of separation hold. Then, for `M̂ = M ∪ ⋃ᵢ rᵢ`:
1. `M̂` is a Hausdorff singular AdS spacetime;
2. its regular part is `M`: `M → M̂` is an isometric embedding onto the regular part, which is dense;
3. every `V_i` embeds isometrically in `M̂`, as an open set, by a map that is `j_i` on `V_i ∖ r_i`;
4. the singular set is the disjoint union of the `r_i`;
5. every `r_i` is a singular line, and a singular line is a connected non-empty part of an `r_i`;
6. every point of `r_i` is of class `{btzFuture}` if `V_i` meets the future line of `ℬ`, `{btzPast}` if
   it meets the past line, and all its links have this type;
7. there is no interaction. -/
theorem printed [Nonempty M] (h : D.IsSeparated) :
    (T2Space D.Space ∧ IsSingularAdSSpacetime D.Space D.str) ∧
    (D.A.IsIsometricEmbedding D.str D.inM ∧ range D.inM = D.str.singᶜ ∧ Dense (range D.inM)) ∧
    (∀ i, (D.P i).str.IsIsometricEmbedding D.str (D.inV i) ∧ IsOpen (range (D.inV i)) ∧
      ∀ x : (D.P i).str.regOpens, D.inV i x = D.inM (D.j i x)) ∧
    (D.str.sing = ⋃ i, D.inV i '' (D.P i).r ∧
      ∀ i k, i ≠ k → Disjoint (D.inV i '' (D.P i).r) (D.inV k '' (D.P k).r)) ∧
    ((∀ i, D.str.IsSingularLine (D.inV i '' (D.P i).r)) ∧
      ∀ ℓ, D.str.IsSingularLine ℓ ↔ IsConnected ℓ ∧ ∃ i, ℓ ⊆ D.inV i '' (D.P i).r) ∧
    (∀ i, ∀ z ∈ D.inV i '' (D.P i).r,
      D.str.HasLineClass z {bif (D.P i).fut then LinkType.btzFuture else LinkType.btzPast} ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        D.str.IsSingLinePointVia z Δ →
          C.linkType = bif (D.P i).fut then LinkType.btzFuture else LinkType.btzPast) ∧
    ∀ z, ¬ D.str.IsInteraction z :=
  ⟨⟨D.t2Space_iff.2 h, (D.isSingularKSpacetimeCentred h).isSingularKSpacetime⟩,
    ⟨D.isIsoEmbedding_inM, D.range_inM, D.dense_range_inM⟩,
    fun i => ⟨D.isIsoEmbedding_inV i, (D.isIsoEmbedding_inV i).isOpenEmbedding.isOpen_range,
      D.inV_reg i⟩,
    ⟨D.str_sing, fun _ _ hik => D.disjoint_line hik⟩,
    ⟨D.isSingularLine_line, fun _ => D.isSingularLine_iff⟩,
    fun _ _ hz => ⟨D.hasLineClass hz, fun _ _ _ _ h => D.linkType_eq hz h⟩,
    D.noInteraction⟩

/-- **How to recognise `M̂`**: `GX.Adjoin.exists_homeomorph` for these data. -/
theorem exists_homeomorph {Y : Type*} [TopologicalSpace Y] {T : SingularKStructure (-1) Y}
    [Nonempty M] {g : M → Y} (hg : D.A.IsIsoEmbedding T g) {h : ∀ i, (D.P i).V → Y}
    (hh : ∀ i, (D.P i).str.IsIsoEmbedding T (h i))
    (hgh : ∀ i (x : (D.P i).str.regOpens), h i x = g (D.j i x))
    (hcov : ∀ y, y ∈ range g ∨ ∃ i, y ∈ range (h i))
    (hdis : ∀ i k, i ≠ k → Disjoint (h i '' (D.P i).r) (h k '' (D.P k).r)) :
    ∃ F : D.Space ≃ₜ Y, (∀ x, F (D.inM x) = g x) ∧ (∀ i x, F (D.inV i x) = h i x) ∧
      D.str.IsIso T F.toOpenPartialHomeomorph := by
  have hr : ∀ i, (fun x : D.Lift i => h i x.down) '' (D.liftStr i).sing = h i '' (D.P i).r := by
    intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.down, sing_piece D i ▸ (SingularChartStructure.mem_ulift_sing _ _).1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← sing_piece] at hx
      exact ⟨ULift.up x, (SingularChartStructure.mem_ulift_sing _ _).2 hx, rfl⟩
  obtain ⟨F, h1, h2, h3⟩ := Adjoin.exists_homeomorph D.isom_lift D.sing_eq hg
    (h := fun i x => h i x.down)
    (fun i => (SingularChartStructure.isIsoEmbedding_down _).comp (hh i))
    (fun i x => hgh i ⟨x.1.down, fun h' => x.2 ((SingularChartStructure.mem_ulift_sing _ _).2 h')⟩)
    (fun y => (hcov y).imp id fun ⟨i, x, hx⟩ => ⟨i, ULift.up x, hx⟩)
    (fun i k hik => by rw [hr, hr]; exact hdis i k hik)
  exact ⟨F, h1, fun i x => h2 i (ULift.up x), h3⟩

end AdjoinLinesData

/-! ## 6. Instances: open sets of one `ℬ` -/

section Instances

variable (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)

instance : Nonempty (adsBTZSpaceRegOpens φ₁ hζ) := nonempty_adsBTZSpaceRegOpens φ₁ hζ

/-- **Pieces of one `ℬ`**: `M = E/⟨γ₀⟩` is the regular part of `ℬ`, the `V_i` are any open sets of
`ℬ` as in `GX.AdSBTZPiece`, and the `j_i` are the inclusions. -/
def adsBTZAdjoin {I : Type w} (V : I → Opens (AdSBTZSpace φ₁ ζ)) (fut : I → Bool)
    (conn : ∀ i, IsConnected ((V i : Set (AdSBTZSpace φ₁ ζ)) ∩
      bif fut i then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ))
    (disj : ∀ i, Disjoint (V i : Set (AdSBTZSpace φ₁ ζ))
      (bif fut i then AdSBTZSpace.pastLine φ₁ ζ else AdSBTZSpace.futureLine φ₁ ζ)) :
    AdjoinLinesData I (adsBTZSpaceRegOpens φ₁ hζ) where
  A := (adsBTZSpaceStructure φ₁ hζ).restrictOpens _
  spacetime := (adsBTZSpace_singular φ₁ hζ).2.2.1.1.restrictOpens _
  sing_eq := by
    ext x
    refine ⟨fun h => x.2 ?_, fun h => h.elim⟩
    have h : (x : AdSBTZSpace φ₁ ζ) ∈ (adsBTZSpaceStructure φ₁ hζ).sing := h
    rwa [adsBTZSpaceStructure, adsBTZSpaceStructureOf_sing] at h
  P i := ⟨φ₁, ζ, hζ, V i, fut i, conn i, disj i⟩
  j i x := ⟨x.1.1, fun h => x.2 (show (x.1.1 : AdSBTZSpace φ₁ ζ) ∈
    (adsBTZSpaceStructure φ₁ hζ).sing by
      rw [adsBTZSpaceStructure, adsBTZSpaceStructureOf_sing]; exact h)⟩
  isom i := by
    set P : AdSBTZPiece := ⟨φ₁, ζ, hζ, V i, fut i, conn i, disj i⟩
    haveI : Nonempty P.str.regOpens := P.nonempty_regOpens
    haveI : Nonempty P.V := P.instNonemptyV
    have h1 : (P.str.restrictOpens P.str.regOpens).IsIsoEmbedding (adsBTZSpaceStructure φ₁ hζ)
        ((Subtype.val : P.V → AdSBTZSpace φ₁ ζ) ∘ Subtype.val) :=
      (P.str.isIsoEmbedding_restrictOpens_val _).comp
        ((adsBTZSpaceStructure φ₁ hζ).isIsoEmbedding_restrictOpens_val _)
    exact ((adsBTZSpaceStructure φ₁ hζ).isIsoEmbedding_restrictOpens_val _).of_comp h1
      (IsOpenEmbedding.of_comp _ (adsBTZSpaceRegOpens φ₁ hζ).isOpen.isOpenEmbedding_subtypeVal
        h1.isOpenEmbedding)

variable {I : Type w} (V : I → Opens (AdSBTZSpace φ₁ ζ)) (fut : I → Bool)
  (conn : ∀ i, IsConnected ((V i : Set (AdSBTZSpace φ₁ ζ)) ∩
    bif fut i then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ))
  (disj : ∀ i, Disjoint (V i : Set (AdSBTZSpace φ₁ ζ))
    (bif fut i then AdSBTZSpace.pastLine φ₁ ζ else AdSBTZSpace.futureLine φ₁ ζ))

/-- In `ℬ` the first condition of separation always holds: a limit in `ℬ` is unique. -/
theorem adsBTZAdjoin_tendsto (i : I) (x : V i)
    (hx : x ∈ ((adsBTZAdjoin φ₁ hζ V fut conn disj).P i).r) (y : adsBTZSpaceRegOpens φ₁ hζ)
    (s : ℕ → ((adsBTZAdjoin φ₁ hζ V fut conn disj).P i).str.regOpens)
    (h1 : Tendsto (fun n => ((s n).1 : V i)) atTop (𝓝 x)) :
    ¬ Tendsto (fun n => (adsBTZAdjoin φ₁ hζ V fut conn disj).j i (s n)) atTop (𝓝 y) := by
  intro h2
  haveI := t2Space_adsBTZSpace φ₁ hζ
  have h1' := (continuous_subtype_val.tendsto x).comp h1
  have h2' := (continuous_subtype_val.tendsto y).comp h2
  have e : (x : AdSBTZSpace φ₁ ζ) = y := tendsto_nhds_unique h1' h2'
  have hx' : (x : AdSBTZSpace φ₁ ζ) ∈
      (bif fut i then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ) := hx
  refine y.2 (e ▸ ?_)
  cases h : fut i <;> rw [h] at hx'
  · exact Or.inl hx'
  · exact Or.inr hx'

variable (ζ) in
/-- The open set `{η x₀ > −1}` of `ℬ`, which contains the line of `η` and does not meet the other one:
`η = −1` for `b = true`, the future line, `η = 1` for `b = false`. -/
def adsBTZHalf (b : Bool) : Opens (AdSBTZSpace φ₁ ζ) :=
  ⟨{z | -1 < (bif b then -1 else 1 : ℝ) * AdSBTZSpace.x₀ φ₁ ζ z},
    isOpen_lt continuous_const (continuous_const.mul (AdSBTZSpace.continuous_x₀ φ₁ ζ))⟩

theorem adsBTZLine_bool (b : Bool) : adsBTZLine φ₁ ζ (bif b then -1 else 1) =
    bif b then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ := by
  unfold adsBTZLine
  cases b
  · simp
  · simp only [cond_true]; rw [if_neg (by norm_num)]

include hζ in
theorem line_subset_adsBTZHalf (b : Bool) :
    (bif b then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ) ⊆
      (adsBTZHalf φ₁ ζ b : Set (AdSBTZSpace φ₁ ζ)) := by
  rw [← adsBTZLine_bool]
  exact adsBTZLine_subset φ₁ hζ (by cases b <;> simp)

include hζ in
theorem adsBTZHalf_conn (b : Bool) : IsConnected ((adsBTZHalf φ₁ ζ b : Set (AdSBTZSpace φ₁ ζ)) ∩
    bif b then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ) := by
  rw [inter_eq_right.2 (line_subset_adsBTZHalf φ₁ hζ b), ← adsBTZLine_bool]
  exact isConnected_adsBTZLine φ₁ hζ (by cases b <;> simp)

include hζ in
theorem adsBTZHalf_disj (b : Bool) : Disjoint (adsBTZHalf φ₁ ζ b : Set (AdSBTZSpace φ₁ ζ))
    (bif b then AdSBTZSpace.pastLine φ₁ ζ else AdSBTZSpace.futureLine φ₁ ζ) := by
  have h := (disjoint_adsBTZLine_neg φ₁ hζ
    (show (bif b then -1 else 1 : ℝ) = 1 ∨ (bif b then -1 else 1 : ℝ) = -1 by cases b <;> simp)).symm
  have e : adsBTZLine φ₁ ζ (-(bif b then -1 else 1 : ℝ)) =
      bif b then AdSBTZSpace.pastLine φ₁ ζ else AdSBTZSpace.futureLine φ₁ ζ := by
    cases b
    · exact adsBTZLine_bool φ₁ true
    · simp only [cond_true, neg_neg]; exact adsBTZLine_bool φ₁ false
  rw [e] at h
  exact h

/-- **The instance**: `M = E/⟨γ₀⟩`, `I` with two elements, the two halves of `ℬ`. -/
def adsBTZAdjoinTwo : AdjoinLinesData Bool (adsBTZSpaceRegOpens φ₁ hζ) :=
  adsBTZAdjoin φ₁ hζ (adsBTZHalf φ₁ ζ) id (adsBTZHalf_conn φ₁ hζ) (adsBTZHalf_disj φ₁ hζ)

include hζ in
theorem disjoint_lines_bool {b b' : Bool} (h : b ≠ b') :
    Disjoint (bif b then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ)
      (bif b' then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ) := by
  have hd := disjoint_pastLine_futureLine φ₁ hζ
  cases b <;> cases b'
  · exact absurd rfl h
  · exact hd
  · exact hd.symm
  · exact absurd rfl h

theorem adsBTZAdjoinTwo_isSeparated : (adsBTZAdjoinTwo φ₁ hζ).IsSeparated := by
  refine ⟨fun i x hx y s h1 => adsBTZAdjoin_tendsto φ₁ hζ _ _ _ _ i x hx y s h1,
    fun i k hik x hx y hy => ?_⟩
  haveI : T2Space (AdSBTZSpace φ₁ ζ) := t2Space_adsBTZSpace φ₁ hζ
  have hxy : (x.1 : AdSBTZSpace φ₁ ζ) ≠ y.1 :=
    Set.disjoint_iff_forall_ne.1 (disjoint_lines_bool φ₁ hζ hik) hx hy
  obtain ⟨U, U', hU, hU', hxU, hyU', hd⟩ := T2Space.t2 (X := AdSBTZSpace φ₁ ζ) hxy
  refine ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU), _,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hU'.mem_nhds hyU'),
    fun a b ha hb hab => Set.disjoint_left.1 hd ha ?_⟩
  have e : (a.1.1 : AdSBTZSpace φ₁ ζ) = b.1.1 := congrArg Subtype.val hab
  exact e ▸ hb

/-- **Instance**, every `φ₁` and `ζ > 0`: `M = E/⟨γ₀⟩`, `I` with two elements, `V_i` the two halves
`{± x₀ > −1}` of `ℬ` and `j_i` the inclusions. All the hypotheses hold, one piece is along the future
line and one along the past line, and the space obtained is `ℬ`: an isomorphism of singular AdS
structures `M̂ ≃ₜ ℬ` that is the inclusion on `M` and on the two halves, and carries the two adjoined
lines to `c₊` and `c`. -/
theorem adsBTZAdjoinTwo_instance :
    let D := adsBTZAdjoinTwo φ₁ hζ
    D.IsSeparated ∧ (D.P true).fut = true ∧ (D.P false).fut = false ∧
    ∃ F : D.Space ≃ₜ AdSBTZSpace φ₁ ζ,
      D.str.IsIso (adsBTZSpaceStructure φ₁ hζ) F.toOpenPartialHomeomorph ∧
      (∀ x, F (D.inM x) = x) ∧ (∀ b (x : adsBTZHalf φ₁ ζ b), F (D.inV b x) = x) ∧
      F '' D.line true = AdSBTZSpace.futureLine φ₁ ζ ∧
      F '' D.line false = AdSBTZSpace.pastLine φ₁ ζ := by
  intro D
  have him : ∀ b, (Subtype.val : adsBTZHalf φ₁ ζ b → AdSBTZSpace φ₁ ζ) '' (D.P b).r =
      bif b then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ := fun b =>
    (Subtype.image_preimage_coe _ _).trans
      (inter_eq_right.2 (line_subset_adsBTZHalf φ₁ hζ b))
  obtain ⟨F, h1, h2, h3⟩ := D.exists_homeomorph (T := adsBTZSpaceStructure φ₁ hζ)
    (g := Subtype.val) ((adsBTZSpaceStructure φ₁ hζ).isIsoEmbedding_restrictOpens_val _)
    (h := fun b => (Subtype.val : adsBTZHalf φ₁ ζ b → AdSBTZSpace φ₁ ζ))
    (fun b => (adsBTZSpaceStructure φ₁ hζ).isIsoEmbedding_restrictOpens_val (adsBTZHalf φ₁ ζ b)
      (h := (D.P b).instNonemptyV))
    (fun _ _ => rfl)
    (fun y => by
      by_cases hy : y ∈ adsBTZSpaceRegOpens φ₁ hζ
      · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
      · rcases not_not.1 hy with hy | hy
        · exact Or.inr ⟨false, ⟨y, line_subset_adsBTZHalf φ₁ hζ false hy⟩, rfl⟩
        · exact Or.inr ⟨true, ⟨y, line_subset_adsBTZHalf φ₁ hζ true hy⟩, rfl⟩)
    (fun b b' hb => by
      have h := disjoint_lines_bool φ₁ hζ hb
      rw [← him b, ← him b'] at h; exact h)
  have hF : ∀ b, F '' D.line b =
      bif b then AdSBTZSpace.futureLine φ₁ ζ else AdSBTZSpace.pastLine φ₁ ζ := fun b => by
    rw [← him b, AdjoinLinesData.line, image_image]
    exact image_congr fun x _ => h2 b x
  exact ⟨adsBTZAdjoinTwo_isSeparated φ₁ hζ, rfl, rfl, F, h3, h1, h2, hF true, hF false⟩

/-- **The second condition of separation is needed**: the same half of `ℬ`, along the future line,
taken twice. Every other hypothesis holds, the first condition of separation too, and `M̂`, with its
line doubled, is not Hausdorff. -/
theorem adsBTZAdjoin_doubled :
    ∃ D : AdjoinLinesData Bool (adsBTZSpaceRegOpens φ₁ hζ),
      (∀ i, ∀ x ∈ (D.P i).r, ∀ y, ∀ s : ℕ → (D.P i).str.regOpens,
        Tendsto (fun n => (s n : (D.P i).V)) atTop (𝓝 x) →
          ¬ Tendsto (fun n => D.j i (s n)) atTop (𝓝 y)) ∧
      ¬ T2Space D.Space := by
  refine ⟨adsBTZAdjoin φ₁ hζ (fun _ => adsBTZHalf φ₁ ζ true) (fun _ => true)
    (fun _ => adsBTZHalf_conn φ₁ hζ true) (fun _ => adsBTZHalf_disj φ₁ hζ true),
    fun i x hx y s h1 => adsBTZAdjoin_tendsto φ₁ hζ _ _ _ _ i x hx y s h1, fun hT => ?_⟩
  set D := adsBTZAdjoin φ₁ hζ (fun _ : Bool => adsBTZHalf φ₁ ζ true) (fun _ => true)
    (fun _ => adsBTZHalf_conn φ₁ hζ true) (fun _ => adsBTZHalf_disj φ₁ hζ true)
  obtain ⟨x, hx⟩ := (D.P true).isConnected_r.nonempty
  obtain ⟨U, hU, U', hU', h⟩ := (D.t2Space_iff.1 hT).2 true false (by simp) x hx x hx
  -- `x` is in the closure of the regular part of the piece
  have hd : Dense (D.P true).str.singᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    refine SingularChartStructure.interior_sing_eq_empty_of_forall_isSingLinePoint fun z hz => ?_
    obtain ⟨L, _, C, Δ, h, -⟩ :=
      (D.P true).exists_isSingLinePointVia ((D.P true).str_sing ▸ hz)
    exact ⟨hz, L, inferInstance, C, Δ, h⟩
  obtain ⟨a, ha, haU⟩ := hd.inter_nhds_nonempty (inter_mem hU hU')
  exact h ⟨a, ha⟩ ⟨a, ha⟩ haU.1 haU.2 rfl

end Instances

end GX
