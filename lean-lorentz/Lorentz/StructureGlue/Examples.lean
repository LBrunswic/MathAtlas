import Lorentz.StructureGlue.LocalClass
import Lorentz.IsometryRigid.Examples

/-!
# Two half planes glued by a boost

Target T-lor-structure-glue (`programme/roadmap.toml`). No label is marked. An instance of
`LorentzStructure.InClass.glue` with two pieces, `TwoPieces.exists_glued`: the half planes `t + x < 1` and
`-1 < t + x` of the Minkowski plane, the first included in the plane, the second embedded by a boost. The
orienting fields of the pieces do not agree in the plane, only their cones.

## SCOPE (disclosed)

* The glued space is the plane, where Minkowski's structure is already a solution: the instance shows that the
  hypotheses are met, with fields that disagree, and nothing more.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

/-- Minkowski space `ℝ × F`, as a structure of any class. -/
def minkowskiStructure (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (k n : ℕ∞ω) :
    LorentzStructure (ℝ × F) k n (ℝ × F) where
  g := minkowski F
  isCk := minkowski_isCkMetric F n
  τ := minkowskiTime F

namespace TwoPieces

/-- The two boosts: the identity, and `(t, x) ↦ ((5 t + 3 x)/4, (3 t + 5 x)/4)`, which doubles `t + x`. -/
def B (i : Bool) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := bif i then boost (5 / 4) (3 / 4) else boost 1 0

/-- Their inverses. -/
def B' (i : Bool) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := bif i then boost (5 / 4) (-(3 / 4)) else boost 1 0

theorem B'_B (i : Bool) (x : ℝ × ℝ) : B' i (B i x) = x := by
  cases i <;> ext <;> simp [B, B', boost_apply] <;> ring

theorem B_B' (i : Bool) (x : ℝ × ℝ) : B i (B' i x) = x := by
  cases i <;> ext <;> simp [B, B', boost_apply] <;> ring

theorem B_isMorOn (i : Bool) (n : ℕ∞ω) (W : Opens (ℝ × ℝ)) :
    (minkowskiTime ℝ).IsMorOn (minkowskiTime ℝ) n W (B i) := by
  cases i
  · exact boost_isMorOn (by norm_num) (by norm_num) n W
  · exact boost_isMorOn (by norm_num) (by norm_num) n W

theorem B'_isMorOn (i : Bool) (n : ℕ∞ω) (W : Opens (ℝ × ℝ)) :
    (minkowskiTime ℝ).IsMorOn (minkowskiTime ℝ) n W (B' i) := by
  cases i
  · exact boost_isMorOn (by norm_num) (by norm_num) n W
  · exact boost_isMorOn (by norm_num) (by norm_num) n W

/-- The pieces: the half planes `t + x < 1` and `-1 < t + x` of the Minkowski plane. -/
def U (i : Bool) : Opens (ℝ × ℝ) :=
  bif i then ⟨{x | -1 < x.1 + x.2}, isOpen_lt continuous_const (continuous_fst.add continuous_snd)⟩
  else ⟨{x | x.1 + x.2 < 1}, isOpen_lt (continuous_fst.add continuous_snd) continuous_const⟩

theorem zero_mem_U (i : Bool) : (0 : ℝ × ℝ) ∈ U i := by
  cases i <;> simp [U, ← SetLike.mem_coe]

/-- The structure of a piece: the restriction of Minkowski's. -/
def piece (i : Bool) : LorentzStructure (ℝ × ℝ) ∞ ∞ (U i) where
  g := (minkowski ℝ).restrict (U i)
  isCk := (minkowski_isCkMetric ℝ ∞).restrict (U i)
  τ := (minkowskiTime ℝ).restrict (U i)

/-- The embeddings: the inclusion of the first piece, the boost of the second. -/
def emb (i : Bool) (x : U i) : ℝ × ℝ := B i x

theorem emb_isOpenEmbedding (i : Bool) : IsOpenEmbedding (emb i) :=
  (Homeomorph.isOpenEmbedding
    { toFun := B i, invFun := B' i, left_inv := B'_B i, right_inv := B_B' i,
      continuous_toFun := (B i).continuous, continuous_invFun := (B' i).continuous }).comp
    (U i).isOpen.isOpenEmbedding_subtypeVal

theorem emb_cover (z : ℝ × ℝ) : ∃ i, z ∈ range (emb i) := by
  by_cases h : z.1 + z.2 < 1
  · exact ⟨false, ⟨z, h⟩, by ext <;> simp [emb, B, boost_apply]⟩
  · refine ⟨true, ⟨B' true z, ?_⟩, B_B' true z⟩
    change -1 < (B' true z).1 + (B' true z).2
    simp only [B', cond_true, boost_apply]
    linarith [not_lt.1 h]

/-- The transitions, by the boost `B j⁻¹ ∘ B i`. -/
theorem transitions (i j : Bool) : ∃ φ : U i → U j, (piece i).IsMor (piece j)
    ⟨emb i ⁻¹' range (emb j), (emb_isOpenEmbedding j).isOpen_range.preimage
      (emb_isOpenEmbedding i).continuous⟩ φ ∧
    ∀ x, emb i x ∈ range (emb j) → emb j (φ x) = emb i x := by
  classical
  let φ : U i → U j := fun x ↦ if h : B' j (B i x) ∈ U j then ⟨_, h⟩ else ⟨0, zero_mem_U j⟩
  have hφ : ∀ x, emb i x ∈ range (emb j) → (φ x).1 = B' j (B i x) := by
    rintro x ⟨y, hy⟩
    have h : B' j (B i x) ∈ U j := by
      have : B i x = B j y := hy.symm
      rw [this, B'_B]
      exact y.2
    simp only [φ, dif_pos h]
  refine ⟨φ, ?_, fun x hx ↦ ?_⟩
  · have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
    refine (TimeOrientation.IsMorOn.corestrict_iff (τN := (minkowskiTime ℝ).restrict (U i))
      (τM := minkowskiTime ℝ) h0 (V := U j)).2 ?_
    have h1 := ((B'_isMorOn j ∞ ⊤).comp h0 (B_isMorOn i ∞ ⊤) fun _ _ ↦ trivial).comp h0
      (TimeOrientation.IsMorOn.val (minkowskiTime ℝ) ∞ h0 (U i)
        ⟨emb i ⁻¹' range (emb j), (emb_isOpenEmbedding j).isOpen_range.preimage
          (emb_isOpenEmbedding i).continuous⟩) fun _ _ ↦ trivial
    exact h1.congr fun x hx ↦ (hφ x hx).symm
  · change B j (φ x).1 = B i x
    rw [hφ x hx, B_B']

/-- **An instance of the gluing**: two half planes of the Minkowski plane, glued by a boost, give a
structure on the plane, and it is flat. Neither embedding is onto, and at `0` the orienting fields `∂_t` of
the two pieces have different images in the plane, so no field of the plane is the image of both. -/
theorem exists_glued :
    (∃ t : LorentzStructure (ℝ × ℝ) ∞ ∞ (ℝ × ℝ),
      t.InClass (fun M _ _ _ g ↦ (minkowski ℝ).IsLocallyIsometricTo ∞ M g) ∧
        ∀ i, (piece i).IsMor t ⊤ (emb i)) ∧
      (∀ i, ¬ Surjective (emb i)) ∧ B false (1, 0) ≠ B true (1, 0) := by
  have h0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine ⟨?_, fun i ↦ ?_, fun h ↦ ?_⟩
  · refine LorentzStructure.InClass.glue (isLocalClass_isLocallyIsometricTo _ h0)
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) ENat.coe_top_add_one.le _ piece
      (fun i x ↦ ⟨⊤, Subtype.val, trivial, ?_⟩) emb emb_isOpenEmbedding emb_cover transitions
    exact (TimeOrientation.IsMorOn.val (minkowskiTime ℝ) ∞ h0 (U i) ⊤).toIsIsometricOn
  · cases i
    · intro h
      obtain ⟨⟨y, hy⟩, h1⟩ := h (1, 0)
      have h2 : y.1 + y.2 < 1 := hy
      have h3 := congrArg Prod.fst h1
      have h4 := congrArg Prod.snd h1
      simp [emb, B, boost_apply] at h3 h4
      linarith
    · intro h
      obtain ⟨⟨y, hy⟩, h1⟩ := h (-2, 0)
      have h2 : -1 < y.1 + y.2 := hy
      have h3 := congrArg Prod.fst h1
      have h4 := congrArg Prod.snd h1
      simp [emb, B, boost_apply] at h3 h4
      linarith
  · have := congrArg Prod.snd h
    norm_num [B, boost_apply] at this

end TwoPieces

end Lorentz
