import GX.BBS.SectorGluing

/-!
# Wedges: massive particles and strings made by removing wedges and gluing

Target `T-gx-sector-gluing` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label): the examples of Theorem B of Chapter 5 of
`lectures/particles`, and its example « Two particles, two strings ». 0 `sorry`, standard axioms only. No row of a paper is claimed.

## Main declarations (namespace `GX.Leaf`)

* `SheetDev.sector x Δ`, the union of the pages `[0, 1]` of a circle `Δ` around `P₀`, carried to `x`, with its edge `x + P₀`; `SheetDev.wedge`, the closed wedge of the
  other directions; `SheetDev.page`, the first page; `SheetDev.turnAt`, the holonomy carried to `x`.
* **`sectorData_wedges`**, `isConeAlong_wedges`, `isConeAt_wedges`: for any family of circles of less than one turn whose closed wedges are two by two disjoint and
  locally finite, the intersection of the sectors satisfies all the hypotheses of `GX.Leaf.sector_gluing`, in every dimension and for every type.
* **`exists_one_sector`**: one sector, of less than one turn, glued to itself is isomorphic to the whole model, for every circle.
* `massDev F α`: the circle of angle `α` around a time-like subspace of codimension 2. **`massive_gluing`**: a locally finite family of massive particles, or
  strings, of angles `α i < 2π`, with disjoint closed wedges, in `ℝ^{1,2+m}`; each edge is a sheet of time-like type and angle `α i`, and nothing else is singular.
* **`exists_one_wedge`**: one wedge of angle `2π − α` removed from `ℝ^{1,2+m}` gives `𝔼_α × ℝᵐ`, `0 < α < 2π`; `exists_model_homeo`, the model over the circle
  of angle `α` is `𝔼_α × ℝᵐ`, `α ≠ 2π`.
* `exists_slab`: two disjoint affine subspaces, the first one time-like, are on the two sides of a slab `{c₁ < ⟨·, n⟩ < c₂}`, `n` unit and orthogonal to both.
* **`exists_two_particles`**: two disjoint time-like affine subspaces of codimension 2 of `ℝ^{1,2+m}`, in any directions, and angles in `[π, 2π[`: wedges can be chosen on the
  two sides of the slab, and the glued space is a Hausdorff singular flat manifold, singular exactly along the two subspaces, with these angles.
* **`exists_two_lines`**, `m = 0`: two time-like lines of `ℝ^{1,2}` which do not meet, parallel or not; the type is the type of record of a line.
  `lines_in_planes`: two lines of velocities of modulus less than `1` in two parallel planes satisfy the hypotheses.

## Hypothesis checklist

| target | here |
|---|---|
| one wedge of angle `2π − α` removed in `ℝ^{1,n}` gives `𝔼_α × ℝ^{n−2}` | ✓ `exists_one_wedge`, `n = 2 + m`, `0 < α < 2π`, edge `x + ℝ (1, 0) × ℝᵐ`, any `x` |
| two parallel massive particles in `ℝ^{1,2}` | ✓ `exists_two_lines` with `lines_in_planes`, equal velocities |
| two particles in relative motion | ✓ the same with different velocities; and every two disjoint time-like lines |
| `α₁, α₂ ∈ ]π, 2π[` | ⚠ weakened: `[π, 2π[` |
| `Λ₁ ⊂ {y = 0}`, `Λ₂ ⊂ {y = ℓ}` | ✓ derived, for every `n`, from « the two subspaces do not meet » (`exists_slab`) |

## SCOPE (disclosed)

* **(a)** Angles less than `π`: the wedge is more than a half-space, and two such wedges can meet. `massive_gluing` applies if they do not; no sufficient condition is
  given here.
* **(b)** In `exists_one_wedge` the edge is a translate of `ℝ (1, 0) × ℝᵐ`. For an edge in any time-like direction the local statement is in `massive_gluing`; that
  the isomorphism is global is `exists_one_sector`, with the model along this subspace.
* **(c)** The isomorphism with the model near each point of an edge is in `massive_gluing`; `exists_two_particles` states the types only.
* **(d)** The wedges of `exists_two_particles` are chosen. That another choice gives an isomorphic spacetime is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Pointwise

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Module

/-! ## 1. The sector of a circle, and the closed wedge -/

section Sector

variable {d : ℕ} {P₀ : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P₀) L]

/-- The points of `x + P₀` and those whose direction at `x + P₀` is in `K`. -/
def dirSet (x : 𝕄 d) (K : Set (Dir P₀)) : Set (𝕄 d) := {y | y - x ∈ P₀ ∨ ∃ τ ∈ K, Points τ (y - x)}

theorem dirSet_mono {x : 𝕄 d} {K K' : Set (Dir P₀)} (h : K ⊆ K') : dirSet x K ⊆ dirSet x K' :=
  fun _ hy => hy.imp id fun ⟨τ, hτ, hp⟩ => ⟨τ, h hτ, hp⟩

/-- A closed set of directions gives a closed set. -/
theorem isClosed_dirSet (x : 𝕄 d) {K : Set (Dir P₀)} (hK : IsClosed K) : IsClosed (dirSet x K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have hy0 : y - x ∉ P₀ := fun h => hy (Or.inl h)
  obtain ⟨τ₀, hτ₀⟩ := exists_points hy0
  have hc : Continuous fun z : 𝕄 d => (Submodule.Quotient.mk (z - x) : 𝕄 d ⧸ P₀) :=
    continuous_quot_mk.comp (continuous_id.sub continuous_const)
  have hne : (Submodule.Quotient.mk (y - x) : 𝕄 d ⧸ P₀) ≠ 0 := fun h => hy0 ((Submodule.Quotient.mk_eq_zero P₀).1 h)
  have hdir : ∀ z : 𝕄 d, (Submodule.Quotient.mk (z - x) : 𝕄 d ⧸ P₀) ≠ 0 → ∀ τ, Points τ (z - x) →
      rayNormalize τ₀ (Submodule.Quotient.mk (z - x) : 𝕄 d ⧸ P₀) = τ := fun z hz τ ⟨c, hc, hp⟩ => by
    refine ray_ext (c := ‖(Submodule.Quotient.mk (z - x) : 𝕄 d ⧸ P₀)‖⁻¹ * c) (mul_pos (inv_pos.2 (norm_pos_iff.2 hz)) hc) ?_
    rw [coe_rayNormalize τ₀ hz, mul_smul, ← hp]
  have h1 : ContinuousAt (fun z : 𝕄 d => rayNormalize τ₀ (Submodule.Quotient.mk (z - x) : 𝕄 d ⧸ P₀)) y :=
    ContinuousAt.comp (g := rayNormalize τ₀) (continuousAt_rayNormalize τ₀ hne) hc.continuousAt
  have h2 : rayNormalize τ₀ (Submodule.Quotient.mk (y - x) : 𝕄 d ⧸ P₀) ∈ Kᶜ := by
    rw [hdir y hne τ₀ hτ₀]; exact fun h => hy (Or.inr ⟨τ₀, h, hτ₀⟩)
  filter_upwards [h1.eventually (hK.isOpen_compl.mem_nhds h2), hc.continuousAt.eventually_ne hne] with z h3 h4
  rintro (h5 | ⟨τ, hτ, h5⟩)
  · exact h4 ((Submodule.Quotient.mk_eq_zero P₀).2 h5)
  · rw [hdir z h4 τ h5] at h3; exact h3 hτ

namespace SheetDev

variable (x : 𝕄 d) (Δ : SheetDev P₀ L)

/-- **The sector** of the pages `[0, 1]` of the circle, carried to `x`. -/
def sector : Set (𝕄 d) := dirSet x (Δ.δ '' Icc 0 1)

/-- **The closed wedge**: what is not in the interior of the sector. -/
def wedge : Set (𝕄 d) := dirSet x (Δ.δ '' Ioo 0 1)ᶜ

/-- The edge `x + P₀`. -/
def edge (_Δ : SheetDev P₀ L) : Set (𝕄 d) := {y | y - x ∈ P₀}

/-- The first page. -/
def page : Set (𝕄 d) := {y | Points (Δ.δ 0) (y - x)}

/-- The holonomy, carried to `x`. -/
def turnAt : 𝐈 d := ⟨AffineEquiv.constVAdd ℝ (𝕄 d) x, Causal.Flat.constVAdd_mem_isom _⟩ * toIsom Δ.A.1 *
  ⟨AffineEquiv.constVAdd ℝ (𝕄 d) (-x), Causal.Flat.constVAdd_mem_isom _⟩

theorem turnAt_smul (y : 𝕄 d) : Δ.turnAt x • y = x + Δ.A.1.1 (y - x) := by
  show x + Δ.A.1.1 (-x + y) = _
  rw [neg_add_eq_sub]

theorem turnAt_sub (y : 𝕄 d) : Δ.turnAt x • y - x = Δ.A.1.1 (y - x) := by rw [turnAt_smul, add_sub_cancel_left]

variable {x Δ}

theorem mem_edge_turnAt {y : 𝕄 d} (hy : y ∈ edge x Δ) : Δ.turnAt x • y = y := by
  rw [turnAt_smul, Δ.A.2 _ hy, add_sub_cancel]

/-- The second page is the image of the first one. -/
theorem mem_turnAt_page {y : 𝕄 d} : y ∈ Δ.turnAt x • page x Δ ↔ Points (Δ.δ 1) (y - x) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    show Points _ (Δ.turnAt x • z - x)
    rw [turnAt_sub, δ_one]; exact Points.smul hz Δ.A
  · intro hy
    refine ⟨(Δ.turnAt x)⁻¹ • y, ?_, smul_inv_smul _ _⟩
    have h1 : Δ.A.1.1 ((Δ.turnAt x)⁻¹ • y - x) = y - x := by rw [← turnAt_sub, smul_inv_smul]
    have h2 := hy.smul Δ.A⁻¹
    rw [δ_one, inv_smul_smul, ← h1] at h2
    have h3 : (Δ.A⁻¹).1.1 (Δ.A.1.1 ((Δ.turnAt x)⁻¹ • y - x)) = (Δ.turnAt x)⁻¹ • y - x := Δ.A.1.1.symm_apply_apply _
    rw [h3] at h2; exact h2

theorem isClosed_sector : IsClosed (sector x Δ) :=
  isClosed_dirSet x (isCompact_Icc.image Δ.isLocalHomeomorph_δ.continuous).isClosed

theorem isClosed_wedge : IsClosed (wedge x Δ) :=
  isClosed_dirSet x (Δ.isLocalHomeomorph_δ.isOpenMap _ isOpen_Ioo).isClosed_compl

theorem isClosed_edge : IsClosed (edge x Δ) := by
  have h := isClosed_dirSet (P₀ := P₀) x isClosed_empty
  convert h using 1
  ext y; simp [edge, dirSet]

theorem edge_subset_sector : edge x Δ ⊆ sector x Δ := fun _ h => Or.inl h

theorem edge_subset_wedge : edge x Δ ⊆ wedge x Δ := fun _ h => Or.inl h

theorem compl_sector_subset_wedge : (sector x Δ)ᶜ ⊆ wedge x Δ := fun y hy => by
  have h0 : y - x ∉ P₀ := fun h => hy (Or.inl h)
  obtain ⟨τ, hτ⟩ := exists_points h0
  exact Or.inr ⟨τ, fun h => hy (Or.inr ⟨τ, image_mono Ioo_subset_Icc_self h, hτ⟩), hτ⟩

theorem page_subset_sector : page x Δ ⊆ sector x Δ := fun _ h => Or.inr ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h⟩

theorem turnAt_page_subset_sector : Δ.turnAt x • page x Δ ⊆ sector x Δ := fun _ h =>
  Or.inr ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, mem_turnAt_page.1 h⟩

theorem page_subset_wedge (hi : InjOn Δ.δ (Icc 0 1)) : page x Δ ⊆ wedge x Δ := fun y h => by
  refine Or.inr ⟨_, ?_, h⟩
  rintro ⟨θ, hθ, e⟩
  exact hθ.1.ne' (hi (Ioo_subset_Icc_self hθ) ⟨le_rfl, zero_le_one⟩ e)

theorem turnAt_page_subset_wedge (hi : InjOn Δ.δ (Icc 0 1)) : Δ.turnAt x • page x Δ ⊆ wedge x Δ := fun y h => by
  refine Or.inr ⟨_, ?_, mem_turnAt_page.1 h⟩
  rintro ⟨θ, hθ, e⟩
  exact hθ.2.ne (hi (Ioo_subset_Icc_self hθ) ⟨zero_le_one, le_rfl⟩ e)

/-- Near a point of the page `θ₀`, the points are on the pages near `θ₀`. -/
theorem eventually_page {θ₀ : ℝ} {y : 𝕄 d} (hy : Points (Δ.δ θ₀) (y - x)) {V : Set ℝ} (hV : V ∈ 𝓝 θ₀) :
    ∀ᶠ z in 𝓝 y, ∃ θ ∈ V, Points (Δ.δ θ) (z - x) := by
  obtain ⟨O, hOV, hO, hθ₀⟩ := mem_nhds_iff.1 hV
  obtain ⟨c, hc, h1⟩ := hy
  obtain ⟨c', hc', h2⟩ := Δ.points θ₀
  have hcc : 0 < c * c'⁻¹ := mul_pos hc (inv_pos.2 hc')
  have hv : y - x - (c * c'⁻¹) • Δ.u θ₀ ∈ P₀ := by
    refine (Submodule.Quotient.mk_eq_zero P₀).1 ?_
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hc'.ne', mul_one,
      sub_self]
  have hopen : IsOpen (leafDev P₀ Δ.u '' (univ ×ˢ O ×ˢ univ)) :=
    Δ.isLocalHomeomorph_leafDev.isOpenMap _ (isOpen_univ.prod (hO.prod isOpen_univ))
  have hmem : y - x ∈ leafDev P₀ Δ.u '' (univ ×ˢ O ×ˢ univ) :=
    ⟨(⟨_, hcc⟩, θ₀, ⟨_, hv⟩), ⟨trivial, hθ₀, trivial⟩, sub_add_cancel _ _⟩
  have hcont : ContinuousAt (fun z : 𝕄 d => z - x) y := (continuous_id.sub continuous_const).continuousAt
  filter_upwards [hcont.eventually (hopen.mem_nhds hmem)] with z ⟨⟨r, θ, v⟩, ⟨_, hθ, _⟩, e⟩
  refine ⟨θ, hOV hθ, ?_⟩
  show Points _ (z - x)
  rw [← e]; exact points_add_smul r.2 θ v

/-- Near the first page, `z` is in the sector or its image by the holonomy is, and both only on the page. -/
theorem eventually_face (hi : InjOn Δ.δ (Icc 0 1)) {y : 𝕄 d} (hy : y ∈ page x Δ) :
    ∀ᶠ z in 𝓝 y, (z ∈ sector x Δ ∨ Δ.turnAt x • z ∈ sector x Δ) ∧ (z ∈ sector x Δ → Δ.turnAt x • z ∈ sector x Δ → z ∈ page x Δ) := by
  have hδ := Δ.isLocalHomeomorph_δ
  obtain ⟨V, hV, hVi⟩ := hi.exists_mem_nhdsSet isCompact_Icc (fun θ _ => hδ.continuous.continuousAt) fun θ _ => by
    obtain ⟨e, he, hee⟩ := hδ θ
    exact ⟨e.source, e.open_source.mem_nhds he, by rw [hee]; exact e.injOn⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hV0 : V ∈ 𝓝 (0 : ℝ) := nhds_le_nhdsSet h01 hV
  have hV1 : (fun θ : ℝ => θ + 1) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    (continuous_add_const (1 : ℝ)).continuousAt.preimage_mem_nhds (by rw [zero_add]; exact nhds_le_nhdsSet h11 hV)
  have hVs : Icc (0 : ℝ) 1 ⊆ V := subset_of_mem_nhdsSet hV
  filter_upwards [eventually_page hy (inter_mem (inter_mem hV0 hV1) (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one))]
    with z ⟨θ, ⟨⟨hθV, hθV'⟩, hθ⟩, hz⟩
  have hz0 : z - x ∉ P₀ := hz.notMem
  have hz' : Points (Δ.δ (θ + 1)) (Δ.turnAt x • z - x) := by rw [turnAt_sub, Δ.δ_add_one]; exact hz.smul Δ.A
  constructor
  · by_cases h0 : 0 ≤ θ
    · exact Or.inl (Or.inr ⟨_, ⟨θ, ⟨h0, hθ.2.le⟩, rfl⟩, hz⟩)
    · exact Or.inr (Or.inr ⟨_, ⟨θ + 1, ⟨by linarith [hθ.1], by linarith [not_le.1 h0]⟩, rfl⟩, hz'⟩)
  · rintro (h1 | ⟨_, ⟨θ₁, hθ₁, rfl⟩, h1⟩) h2
    · exact absurd h1 hz0
    rcases h2 with h2 | ⟨_, ⟨θ₂, hθ₂, rfl⟩, h2⟩
    · exact absurd h2 hz'.notMem
    have e1 : θ = θ₁ := hVi hθV (hVs hθ₁) (hz.unique h1)
    have e2 : θ + 1 = θ₂ := hVi hθV' (hVs hθ₂) (hz'.unique h2)
    have e3 : θ = 0 := le_antisymm (by linarith [hθ₂.2]) (e1 ▸ hθ₁.1)
    show Points (Δ.δ 0) (z - x)
    rw [← e3]; exact hz

/-- A point of the sector which is neither on the edge nor on the two pages is interior. -/
theorem sector_mem_nhds {y : 𝕄 d} (hy : y ∈ sector x Δ) (h0 : y ∉ edge x Δ) (h1 : y ∉ page x Δ)
    (h2 : y ∉ Δ.turnAt x • page x Δ) : sector x Δ ∈ 𝓝 y := by
  rcases hy with hy | ⟨_, ⟨θ, hθ, rfl⟩, hy⟩
  · exact absurd hy h0
  have hθ' : θ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hθ.1 fun h => h1 ?_, lt_of_le_of_ne hθ.2 fun h => h2 (mem_turnAt_page.2 ?_)⟩
    · show Points (Δ.δ 0) (y - x); rw [h]; exact hy
    · rw [← h]; exact hy
  filter_upwards [eventually_page hy (isOpen_Ioo.mem_nhds hθ')] with z ⟨θ', h3, h4⟩
  exact Or.inr ⟨_, ⟨θ', Ioo_subset_Icc_self h3, rfl⟩, h4⟩

theorem closure_page_subset : closure (page x Δ) ⊆ page x Δ ∪ edge x Δ := by
  refine (closure_minimal ?_ (isClosed_dirSet x (isClosed_singleton (x := Δ.δ 0)))).trans ?_
  · exact fun y hy => Or.inr ⟨_, rfl, hy⟩
  · rintro y (hy | ⟨_, rfl, hy⟩)
    · exact Or.inr hy
    · exact Or.inl hy

/-- At each point of the edge the sector is the cone over the circle, at every distance. -/
theorem isConeAt_sector (hi : InjOn Δ.δ (Icc 0 1)) {A : Type*} {F Λ : Set (𝕄 d)} {P : A → Set (𝕄 d)} {σ : A → 𝐈 d} {z : 𝕄 d}
    (hz : z ∈ edge x Δ) {a : A} (hσ : σ a = Δ.turnAt x) {R : ℝ}
    (hev : ∀ y, ‖y - z‖ < R → (y ∈ F ↔ y ∈ sector x Δ) ∧ (y ∈ Λ ↔ y ∈ edge x Δ) ∧ (y ∈ P a ↔ y ∈ page x Δ) ∧
      (y ∈ σ a • P a → y ∈ Δ.turnAt x • page x Δ) ∧ ∀ b, b ≠ a → y ∉ P b ∧ y ∉ σ b • P b) :
    IsConeOn F Λ P σ z Δ a R := by
  have hshift : ∀ y, (Submodule.Quotient.mk (y - x) : 𝕄 d ⧸ P₀) = Submodule.Quotient.mk (y - z) := fun y => by
    refine (Submodule.Quotient.eq P₀).2 ?_
    rw [sub_sub_sub_cancel_left]; exact hz
  have h1 : ∀ y, y - x ∈ P₀ ↔ y - z ∈ P₀ := fun y => by
    rw [← Submodule.Quotient.mk_eq_zero, hshift, Submodule.Quotient.mk_eq_zero]
  have h2 : ∀ τ y, Points τ (y - x) ↔ Points τ (y - z) := fun τ y => by unfold Points; rw [hshift]
  refine ⟨hi, fun v => ?_, fun y hy => ((hev y hy).2.1).trans (h1 y), fun y hy h0 => ?_, fun y hy h0 => ?_, fun y hy hyP => ?_,
    fun y hy => (hev y hy).2.2.2.2⟩
  · rw [hσ, turnAt_smul, add_sub_right_comm, map_add, Δ.A.2 _ hz]; abel
  · rw [(hev y hy).1]
    constructor
    · rintro (h3 | ⟨_, ⟨θ, hθ, rfl⟩, h3⟩)
      · exact absurd ((h1 y).1 h3) h0
      · exact ⟨θ, hθ, (h2 _ y).1 h3⟩
    · rintro ⟨θ, hθ, h3⟩; exact Or.inr ⟨_, ⟨θ, hθ, rfl⟩, (h2 _ y).2 h3⟩
  · rw [(hev y hy).2.2.1]; exact h2 _ y
  · exact (h2 _ y).1 (mem_turnAt_page.1 ((hev y hy).2.2.2.1 hyP))

end SheetDev

end Sector

/-! ## 2. Several disjoint wedges -/

section Family

variable {d : ℕ} {ι : Type*} {P₀ : ι → Submodule ℝ (𝕄 d)} {L : ι → Type} [∀ i, TopologicalSpace (L i)]
  [∀ i, ChartedSpace (Dir (P₀ i)) (L i)] (x : ι → 𝕄 d) (Δ : ∀ i, SheetDev (P₀ i) (L i))

/-- **What is left when the interiors of the wedges are removed.** -/
def wedgeRest : Set (𝕄 d) := ⋂ i, (Δ i).sector (x i)

/-- The edges. -/
def wedgeEdges : Set (𝕄 d) := ⋃ i, (Δ i).edge (x i)

variable {x Δ}

theorem IsConeOn.isConeAt {P₀ : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P₀) L] {Δ : SheetDev P₀ L}
    {A : Type*} {F Λ : Set (𝕄 d)} {P : A → Set (𝕄 d)} {σ : A → 𝐈 d} {x : 𝕄 d} {a : A} {R : ℝ} (H : IsConeOn F Λ P σ x Δ a R) (hR : 0 < R) :
    IsConeAt F Λ P σ x Δ := by
  refine ⟨H.injOn, a, H.hol, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hR] with y hy
  rw [mem_ball_iff_norm] at hy
  exact ⟨H.edge y hy, fun h => ⟨H.mem y hy h, H.face y hy h⟩, H.other y hy⟩

section

variable (hi : ∀ i, InjOn (Δ i).δ (Icc 0 1)) (hd : Pairwise fun i j => Disjoint ((Δ i).wedge (x i)) ((Δ j).wedge (x j)))
  (hl : LocallyFinite fun i => (Δ i).wedge (x i))
include hd

theorem mem_sector_of_mem_wedge {i j : ι} (hij : i ≠ j) {y : 𝕄 d} (hy : y ∈ (Δ i).wedge (x i)) : y ∈ (Δ j).sector (x j) :=
  by_contra fun h => disjoint_left.1 (hd hij) hy (SheetDev.compl_sector_subset_wedge h)

/-- A point of a wedge, in its sector, is in what is left. -/
theorem mem_wedgeRest {i : ι} {y : 𝕄 d} (hy : y ∈ (Δ i).wedge (x i)) (hy' : y ∈ (Δ i).sector (x i)) : y ∈ wedgeRest x Δ := by
  refine mem_iInter.2 fun j => ?_
  by_cases hij : i = j
  · subst hij; exact hy'
  · exact mem_sector_of_mem_wedge hd hij hy

include hl in
/-- Near a point of a wedge, the others are not seen. -/
theorem eventually_other {i : ι} {y : 𝕄 d} (hy : y ∈ (Δ i).wedge (x i)) :
    ∀ᶠ z in 𝓝 y, (∀ j, j ≠ i → z ∉ (Δ j).wedge (x j)) ∧ (z ∈ wedgeRest x Δ ↔ z ∈ (Δ i).sector (x i)) := by
  have h1 : IsClosed (⋃ j : {j // j ≠ i}, (Δ j.1).wedge (x j.1)) :=
    (hl.comp_injective Subtype.val_injective).isClosed_iUnion fun j => SheetDev.isClosed_wedge
  have h2 : y ∉ ⋃ j : {j // j ≠ i}, (Δ j.1).wedge (x j.1) := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd j.2.symm) hy hj
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with z hz
  have h3 : ∀ j, j ≠ i → z ∉ (Δ j).wedge (x j) := fun j hj h => hz (mem_iUnion.2 ⟨⟨j, hj⟩, h⟩)
  refine ⟨h3, fun h => mem_iInter.1 h i, fun h => mem_iInter.2 fun j => ?_⟩
  by_cases hij : j = i
  · subst hij; exact h
  · exact by_contra fun h' => h3 j hij (SheetDev.compl_sector_subset_wedge h')

include hi hl in
/-- **Disjoint wedges give a closed set with faces**: for a locally finite family of circles, each with less than one turn on `[0, 1]`, whose closed
wedges are disjoint, what is left when the interiors of the wedges are removed, with one page for each, glued by the holonomies. -/
theorem sectorData_wedges : SectorData (wedgeRest x Δ) (wedgeEdges x Δ) (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i)) := by
  have hp := fun i => SheetDev.page_subset_wedge (x := x i) (hi i)
  have hp' := fun i => SheetDev.turnAt_page_subset_wedge (x := x i) (hi i)
  have he := fun i => SheetDev.edge_subset_wedge (x := x i) (Δ := Δ i)
  have hdis : ∀ i, Disjoint ((Δ i).page (x i)) ((Δ i).turnAt (x i) • (Δ i).page (x i)) := fun i =>
    disjoint_left.2 fun y h1 h2 => zero_ne_one (hi i ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (Points.unique h1 (SheetDev.mem_turnAt_page.1 h2)))
  have hdis' : ∀ {i j : ι} {S S' : Set (𝕄 d)}, i ≠ j → S ⊆ (Δ i).wedge (x i) → S' ⊆ (Δ j).wedge (x j) → Disjoint S S' :=
    fun hij h h' => (hd hij).mono h h'
  refine
    { isClosed := isClosed_iInter fun i => SheetDev.isClosed_sector
      isClosed_edge := (hl.subset he).isClosed_iUnion fun i => SheetDev.isClosed_edge
      edge_subset := iUnion_subset fun i y hy => mem_wedgeRest hd (he i hy) (SheetDev.edge_subset_sector hy)
      subset := fun i y hy => mem_wedgeRest hd (hp i hy) (SheetDev.page_subset_sector hy)
      image := fun i y hy => mem_wedgeRest hd (hp' i hy) (SheetDev.turnAt_page_subset_sector hy)
      disj := fun i j => ?_
      disj_face := fun i j hij => ⟨hdis' hij (hp i) (hp j), hdis' hij (hp' i) (hp' j)⟩
      disj_edge := fun i => ⟨?_, ?_⟩
      locallyFinite := hl.subset hp
      locallyFinite_image := hl.subset hp'
      closure := fun i y hy => (SheetDev.closure_page_subset hy).imp id fun h => mem_iUnion.2 ⟨i, h⟩
      fix := fun i y hy hyP => SheetDev.mem_edge_turnAt ((SheetDev.closure_page_subset hy).resolve_left hyP)
      face := fun i y hy => ?_
      inner := fun y hy hyΛ hyP => ?_ }
  · by_cases hij : i = j
    · subst hij; exact hdis i
    · exact hdis' hij (hp i) (hp' j)
  · refine disjoint_left.2 fun y h1 h2 => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 h2
    by_cases hij : i = j
    · subst hij; exact Points.notMem h1 hj
    · exact disjoint_left.1 (hd hij) (hp i h1) (he j hj)
  · refine disjoint_left.2 fun y h1 h2 => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 h2
    by_cases hij : i = j
    · subst hij; exact Points.notMem (SheetDev.mem_turnAt_page.1 h1) hj
    · exact disjoint_left.1 (hd hij) (hp' i h1) (he j hj)
  · have hc : ContinuousAt (fun z : 𝕄 d => (Δ i).turnAt (x i) • z) y := (continuous_const_smul _).continuousAt
    filter_upwards [SheetDev.eventually_face (hi i) hy, eventually_other hd hl (hp i hy),
      hc.eventually (eventually_other hd hl (hp' i (smul_mem_smul_set hy)))] with z h1 h2 h3
    rw [h2.2, h3.2]; exact h1
  · -- a point off the faces and the edges
    by_cases h0 : ∃ i, y ∈ (Δ i).wedge (x i)
    · obtain ⟨i, hyi⟩ := h0
      filter_upwards [eventually_other hd hl hyi, SheetDev.sector_mem_nhds (mem_iInter.1 hy i)
        (fun h => hyΛ (mem_iUnion.2 ⟨i, h⟩)) (hyP i).1 (hyP i).2] with z h1 h2
      exact h1.2.2 h2
    · have h1 : IsClosed (⋃ i, (Δ i).wedge (x i)) := hl.isClosed_iUnion fun i => SheetDev.isClosed_wedge
      filter_upwards [h1.isOpen_compl.mem_nhds fun h => h0 (mem_iUnion.1 h)] with z hz
      exact mem_iInter.2 fun i => by_contra fun h => hz (mem_iUnion.2 ⟨i, SheetDev.compl_sector_subset_wedge h⟩)

include hi hl in
/-- At a point of the `i`-th edge, what is left is the cone over the `i`-th circle. -/
theorem isConeAt_wedges {i : ι} {z : 𝕄 d} (hz : z ∈ (Δ i).edge (x i)) :
    IsConeAt (wedgeRest x Δ) (wedgeEdges x Δ) (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i)) z (Δ i) := by
  have he := fun i => SheetDev.edge_subset_wedge (x := x i) (Δ := Δ i)
  obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_other hd hl (he i hz))
  simp only [dist_eq_norm] at hb
  refine (SheetDev.isConeAt_sector (a := i) (R := R) (hi i) hz rfl fun y hy => ?_).isConeAt hR
  obtain ⟨h1, h2⟩ := hb hy
  refine ⟨h2, ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, h⟩⟩, Iff.rfl, id, fun j hj =>
    ⟨fun h => h1 j hj (SheetDev.page_subset_wedge (hi j) h), fun h => h1 j hj (SheetDev.turnAt_page_subset_wedge (hi j) h)⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  by_cases hij : j = i
  · subst hij; exact hj
  · exact absurd (he j hj) (h1 j hij)

include hi hl in
theorem isConeAlong_wedges :
    IsConeAlong (wedgeRest x Δ) (wedgeEdges x Δ) (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i)) := fun z hz => by
  obtain ⟨i, hi'⟩ := mem_iUnion.1 hz
  exact ⟨P₀ i, L i, _, _, Δ i, isConeAt_wedges hi hd hl hi'⟩

end

end Family

/-! ## 3. One wedge gives the model -/

section One

variable {d : ℕ} {P₀ : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P₀) L] {Δ : SheetDev P₀ L}

/-- **When `F` is the whole cone, the glued space is the whole model**: `coneMap` is a homeomorphism of `ℂ × P₀` onto the glued space, and an isomorphism of
the structures. -/
theorem exists_cone_homeo {A : Type*} {F Λ : Set (𝕄 d)} {P : A → Set (𝕄 d)} {σ : A → 𝐈 d} (h : SectorData F Λ P σ) {xF : F} {a : A}
    (H : ∀ R, IsConeOn F Λ P σ (xF : 𝕄 d) Δ a R) : ∃ Φ : (ℂ × P₀) ≃ₜ SectorQuot F P σ, (∀ q, Φ q = coneMap P σ Δ xF q) ∧
      Δ.presentation.IsIso h.presentation Φ.toOpenPartialHomeomorph := by
  haveI : ProperSpace (𝕄 d) := FiniteDimensional.proper ℝ (𝕄 d)
  obtain ⟨K, hK1, hK⟩ := exists_coneBound Δ
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  -- a chart which contains a given parameter
  have hchart : ∀ q : ℂ × P₀, ∃ e : OpenPartialHomeomorph (ℂ × P₀) (SectorQuot F P σ), q ∈ e.source ∧ (∀ q, e q = coneMap P σ Δ xF q) ∧
      Δ.presentation.IsIso h.presentation e := by
    intro q
    have hc : IsCompact (sectorCls F P σ ⁻¹' {coneMap P σ Δ xF q}) :=
      (isProperMap_iff_isClosedMap_and_compact_fibers.1 h.isProperMap_cls).2.2 _
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn (f := fun y : F => (y : 𝕄 d) - xF) (by fun_prop)
    set ε := ‖q‖ + 2 * K * (|B| + 1) + 1 with hε
    have hB0 := abs_nonneg B
    have hε0 : 0 < ε := by positivity
    obtain ⟨e, he, hs, hmem⟩ := exists_coneParam h (H (K * ε + 1)) hε0 hK1 hK (by linarith)
    refine ⟨e, hmem q ?_ fun y hy => ?_, he, isIso_coneMap h (H (K * ε + 1)) hK1 (fun r hr θ hθ v => (hK r hr θ hθ v).1) (by linarith) he hs⟩
    · rw [mem_ball_zero_iff]
      have : 0 ≤ 2 * K * (|B| + 1) := by positivity
      linarith
    · refine ((hB y hy).trans (le_abs_self B)).trans_lt ?_
      rw [lt_div_iff₀ (by positivity)]
      have := norm_nonneg q
      nlinarith
  have hinj : Function.Injective (coneMap P σ Δ xF) := fun q q' e => by
    set ε := max ‖q‖ ‖q'‖
    exact coneMap_injOn h (H (K * ε + 1)) (fun r hr θ hθ v => (hK r hr θ hθ v).1) (lt_add_one _) hK0.le
      (mem_closedBall_zero_iff.2 (le_max_left _ _)) (mem_closedBall_zero_iff.2 (le_max_right _ _)) e
  have hsurj : Function.Surjective (coneMap P σ Δ xF) := fun z => by
    obtain ⟨y, rfl⟩ := isQuotientMap_sectorCls.surjective z
    obtain ⟨q, -, hq⟩ := exists_coneMap_eq h (H (K * (K * ‖(y : 𝕄 d) - xF‖) + 1)) hK1 hK (y := y) (lt_add_one _)
    exact ⟨q, hq⟩
  have hloc : IsLocalHomeomorph (coneMap P σ Δ xF) := fun q => by
    obtain ⟨e, hq, he, -⟩ := hchart q
    exact ⟨e, hq, (funext he).symm⟩
  let Φ : (ℂ × P₀) ≃ₜ SectorQuot F P σ :=
    (Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hloc.continuous hloc.isOpenMap
  refine ⟨Φ, fun _ => rfl, SingularChartStructure.isIso_of_eventually_eq fun q _ => ?_⟩
  obtain ⟨e, hq, he, hiso⟩ := hchart q
  exact ⟨e, hq, Eventually.of_forall fun q => (he q).symm, hiso⟩

/-- One sector, as a closed set with one face. -/
theorem sectorData_one (x : 𝕄 d) (hi : InjOn Δ.δ (Icc 0 1)) :
    SectorData (Δ.sector x) (Δ.edge x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x) := by
  have hdis : Disjoint (Δ.page x) (Δ.turnAt x • Δ.page x) :=
    disjoint_left.2 fun y h1 h2 => zero_ne_one (hi ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      (Points.unique h1 (SheetDev.mem_turnAt_page.1 h2)))
  exact
    { isClosed := SheetDev.isClosed_sector
      isClosed_edge := SheetDev.isClosed_edge
      edge_subset := SheetDev.edge_subset_sector
      subset := fun _ => SheetDev.page_subset_sector
      image := fun _ => SheetDev.turnAt_page_subset_sector
      disj := fun _ _ => hdis
      disj_face := fun a b hab => absurd (Subsingleton.elim a b) hab
      disj_edge := fun _ => ⟨disjoint_left.2 fun _ h1 h2 => Points.notMem h1 h2,
        disjoint_left.2 fun _ h1 h2 => Points.notMem (SheetDev.mem_turnAt_page.1 h1) h2⟩
      locallyFinite := locallyFinite_of_finite _
      locallyFinite_image := locallyFinite_of_finite _
      closure := fun _ => SheetDev.closure_page_subset
      fix := fun _ y hy hyP => SheetDev.mem_edge_turnAt ((SheetDev.closure_page_subset hy).resolve_left hyP)
      face := fun _ _ hy => SheetDev.eventually_face hi hy
      inner := fun _ hy h0 hyP => SheetDev.sector_mem_nhds hy h0 (hyP ()).1 (hyP ()).2 }

/-- **A model is one sector with its two end pages glued**, for every circle whose developing map is injective on `[0, 1]`, that is, with less than one
turn: the sector of the pages `[0, 1]` carried to `x`, its first page glued to the last one by the holonomy, is isomorphic to the whole
model along `P₀` over the circle. -/
theorem exists_one_sector (x : 𝕄 d) (hi : InjOn Δ.δ (Icc 0 1)) :
    (∃! S : SingularGXStructure (𝐈 d) (𝕄 d) (SectorQuot (Δ.sector x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x)),
      IsSectorStr (Λ := Δ.edge x) S) ∧
    ∀ S : SingularGXStructure (𝐈 d) (𝕄 d) (SectorQuot (Δ.sector x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x)),
      IsSectorStr (Λ := Δ.edge x) S → ∃ Φ : (ℂ × P₀) ≃ₜ SectorQuot (Δ.sector x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x),
        Δ.model.toChartStructure.IsIso S.toChartStructure Φ.toOpenPartialHomeomorph := by
  have h := sectorData_one x hi
  have hx : x ∈ Δ.edge x := by show x - x ∈ P₀; rw [sub_self]; exact P₀.zero_mem
  have H : ∀ R, IsConeOn (Δ.sector x) (Δ.edge x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x) x Δ () R := fun R =>
    SheetDev.isConeAt_sector (A := Unit) (P := fun _ => Δ.page x) (σ := fun _ => Δ.turnAt x) (a := ()) hi hx rfl fun y _ =>
      ⟨Iff.rfl, Iff.rfl, Iff.rfl, id, fun b hb => absurd (Subsingleton.elim b ()) hb⟩
  obtain ⟨Φ, -, hΦ⟩ := exists_cone_homeo h (xF := ⟨x, SheetDev.edge_subset_sector hx⟩) H
  have hΛ : IsSkeletal (h.presentation).sing := by
    have h1 : (h.presentation).sing = Φ '' {q : ℂ × P₀ | q.1 = 0} := by
      ext z
      obtain ⟨q, rfl⟩ := Φ.surjective z
      refine (hΦ.1 q trivial).trans ⟨fun hq => ⟨q, hq, rfl⟩, ?_⟩
      rintro ⟨q', hq', e⟩; rw [← Φ.injective e]; exact hq'
    have h2 : IsPortly {q : ℂ × P₀ | q.1 = 0}ᶜ := isSkeletal_axis
    have h3 := h2.image_of_isOpenMap Φ.continuous Φ.isOpenMap Φ.surjective
    rw [image_compl_eq Φ.bijective] at h3
    rw [h1]; exact h3
  obtain ⟨h1, h2⟩ := h.existsUnique_str hΛ
  refine ⟨h1, fun S hS => ⟨Φ, ?_⟩⟩
  rw [(h2 S hS).1]
  exact ((SingularChartStructure.isIso_iff_toChartStructure (A := Δ.presentation) (B := h.presentation) isSkeletal_axis hΛ).1 hΦ).1

end One

/-! ## 4. Massive particles and strings -/

section Massive

open scoped Real
open Causal.Flat (lorentz minkOrth)

/-- `ℝᵐ`. -/
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

/-- The form of `ℝ^{1,d}`. -/
local notation "𝐐" => Causal.Flat.minkQ

/-- Its polar form. -/
local notation "𝐁" => Causal.Flat.minkB

variable {m : ℕ} (F : Frame 2 m) (α : ℝ) [hα : Fact (0 < α)]

/-- The time-like subspace `F(ℝ (1, 0) × ℝᵐ)`. -/
abbrev massSub : Submodule ℝ (𝕄 (2 + m)) := F.leaf (ℝ ∙ ((HS.pole 2 : HS 2) : 𝕄 2))

/-- The structure of `ℝ/αℤ` as the circle of the sheet `massSub F`. -/
@[reducible] def massCharts : ChartedSpace (Dir (massSub F)) (AddCircle α) := sheetCharts F (coneApexCircle α)

/-- **The circle of angle `α` around `massSub F`**: the page `θ` is the one of the direction of angle `αθ`. -/
def massDev : letI := massCharts F α; SheetDev (massSub F) (AddCircle α) :=
  lineSheetDev F (coneApexCircle α) (coneApexDevData α)

theorem massDev_u (θ : ℝ) : letI := massCharts F α; (massDev F α).u θ = F (coneApexDir (α * θ), 0) := rfl

theorem coneApexDir_snd (a : ℝ) : (coneApexDir a).2 = massRepr (Complex.exp (a * Complex.I)) := by
  show Complex.orthonormalBasisOneI.repr ((Circle.exp a : Circle) : ℂ) = _
  rw [Circle.coe_exp]; rfl

/-- **The pages**: `F(v, w)` is on the page `θ` iff the space part of `v` is a positive multiple of the vector of angle `αθ`. -/
theorem massDev_points {θ : ℝ} {v : 𝕄 2} {w : 𝔼 m} : letI := massCharts F α
    Points ((massDev F α).δ θ) (F (v, w)) ↔ ∃ r : ℝ, 0 < r ∧ v.2 = r • (coneApexDir (α * θ)).2 := by
  letI := massCharts F α
  have hpole : ∀ u : 𝕄 2, u ∈ ℝ ∙ ((HS.pole 2 : HS 2) : 𝕄 2) ↔ u.2 = 0 := fun u => by
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩; simp [HS.pole]
    · intro h; exact ⟨u.1, Prod.ext (by simp [HS.pole]) (by simp [HS.pole, h])⟩
  have key : ∀ r : ℝ, (Submodule.Quotient.mk (F (v, w)) : 𝕄 (2 + m) ⧸ massSub F) = r • Submodule.Quotient.mk ((massDev F α).u θ) ↔
      v.2 = r • (coneApexDir (α * θ)).2 := fun r => by
    rw [massDev_u, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← F.smul_fst]
    have h1 : F (v, w) - F (r • coneApexDir (α * θ), 0) = F (v - r • coneApexDir (α * θ), w) := by
      have := (map_sub F.toEquiv (v, w) (r • coneApexDir (α * θ), (0 : 𝔼 m))).symm
      rw [this]; congr 1; exact Prod.ext rfl (sub_zero w)
    rw [h1, F.apply_mem_leaf, hpole, Prod.snd_sub, sub_eq_zero]; rfl
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨c', hc', h'⟩ := (massDev F α).points θ
    refine ⟨c * c'⁻¹, mul_pos hc (inv_pos.2 hc'), (key _).1 ?_⟩
    rw [h, h', smul_smul, mul_assoc, inv_mul_cancel₀ hc'.ne', mul_one]
  · rintro ⟨r, hr, h⟩
    exact ((massDev F α).points θ).of_eq hr ((key r).2 h)

/-- For `α < 2π` the pages of `[0, 1]` are different. -/
theorem massDev_injOn (h2 : α < 2 * π) : letI := massCharts F α; InjOn (massDev F α).δ (Icc 0 1) := by
  letI := massCharts F α
  intro θ hθ θ' hθ' e
  have h1 := (massDev F α).points θ
  rw [e, massDev_u, massDev_points] at h1
  obtain ⟨r, hr, h⟩ := h1
  rw [coneApexDir_snd, coneApexDir_snd, ← map_smul] at h
  have h3 := massRepr.injective h
  have h4 := congrArg norm h3
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.le] at h4
  rw [← h4, one_smul, Complex.exp_eq_exp_iff_exists_int] at h3
  obtain ⟨k, hk⟩ := h3
  have h5 : α * θ = α * θ' + k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa using this
  have hα0 := hα.out
  have hk0 : k = 0 := by
    have h6 : |(k : ℝ) * (2 * π)| < 2 * π := by
      have : (k : ℝ) * (2 * π) = α * (θ - θ') := by linarith
      rw [this, abs_mul, abs_of_pos hα0]
      have h7 : |θ - θ'| ≤ 1 := abs_le.2 ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.2, hθ'.1]⟩
      nlinarith
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h6
    have h8 : |(k : ℝ)| < 1 := by
      by_contra hcon
      have := Real.two_pi_pos
      nlinarith [not_lt.1 hcon]
    have h9 : |k| < 1 := by exact_mod_cast h8
    exact Int.abs_lt_one_iff.1 h9
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at h5
  exact mul_left_cancel₀ hα0.ne' h5

/-- **The closed wedge is in a half-space**, `π ≤ α`: it is behind the hyperplane orthogonal to the middle page. -/
theorem massDev_wedge_subset (h1 : π ≤ α) (h2 : α < 2 * π) (x : 𝕄 (2 + m)) : letI := massCharts F α
    (massDev F α).wedge x ⊆ {y | 𝐁 (y - x) (F (coneApexDir (α / 2), 0)) ≤ 0} := by
  letI := massCharts F α
  intro y hy
  obtain ⟨⟨v, w⟩, hvw⟩ := F.exists_apply_eq (y - x)
  have hB : 𝐁 (y - x) (F (coneApexDir (α / 2), 0)) = inner ℝ v.2 (coneApexDir (α / 2)).2 := by
    rw [← hvw, F.minkB_apply, inner_zero_right, add_zero]
    simp [Causal.Flat.minkB, coneApexDir]
  show 𝐁 (y - x) (F (coneApexDir (α / 2), 0)) ≤ 0
  rw [hB]
  have hα0 := hα.out
  by_cases h0 : v.2 = 0
  · rw [h0, inner_zero_left]
  -- the angle of `v` in `[0, 2π[`
  set z : ℂ := massRepr.symm v.2 with hz
  have hz0 : z ≠ 0 := fun h => h0 (by rw [← massRepr.apply_symm_apply v.2, ← hz, h, map_zero])
  set φ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * π with hφ
  have hφ1 : 0 ≤ φ ∧ φ < 2 * π := by
    rw [hφ]; split_ifs with h
    · exact ⟨h, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [not_le.1 h]⟩
  have hφ2 : z = ‖z‖ • Complex.exp (φ * Complex.I) := by
    have h3 : Complex.exp (φ * Complex.I) = Complex.exp (z.arg * Complex.I) := by
      rw [hφ]; split_ifs with h
      · rfl
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [h3, Complex.real_smul]; exact (Complex.norm_mul_exp_arg_mul_I z).symm
  have hv : v.2 = ‖z‖ • (coneApexDir φ).2 := by
    rw [coneApexDir_snd, ← map_smul, ← hφ2, hz, LinearIsometryEquiv.apply_symm_apply]
  have hinner : inner ℝ (coneApexDir φ).2 (coneApexDir (α / 2)).2 = Real.cos (φ - α / 2) := by
    rw [coneApexDir_snd, coneApexDir_snd, LinearIsometryEquiv.inner_map_map, Complex.inner, ← Complex.exp_conj, ← Complex.exp_add]
    have : ((α / 2 : ℝ) : ℂ) * Complex.I + (starRingEnd ℂ) (φ * Complex.I) = ((α / 2 - φ : ℝ) : ℂ) * Complex.I := by
      simp; ring
    rw [this, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]; congr 1; ring
  rw [hv, real_inner_smul_left, hinner]
  refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
  -- `φ` is not in `]0, α[`
  have hout : φ = 0 ∨ α ≤ φ := by
    by_contra hcon
    push Not at hcon
    have h3 : 0 < φ := lt_of_le_of_ne hφ1.1 (Ne.symm hcon.1)
    have h4 : Points ((massDev F α).δ (φ / α)) (y - x) := by
      rw [← hvw, massDev_points]
      exact ⟨‖z‖, norm_pos_iff.2 hz0, by rw [mul_div_cancel₀ _ hα0.ne']; exact hv⟩
    rcases hy with hy | ⟨τ, hτ, hy⟩
    · exact h4.notMem hy
    · exact hτ ⟨φ / α, ⟨div_pos h3 hα0, (div_lt_one hα0).2 hcon.2⟩, h4.unique hy⟩
  rcases hout with h3 | h3
  · rw [h3, zero_sub, Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hφ1.2])

/-- The type of the circle of angle `α`. -/
theorem massCircle_antiClass : (coneApexCircle α).linkType.antiClass = {.timelike true α, .timelike false α} := by
  have hp : 𝐐 (((coneApexCircle α).pt : HS 2) : 𝕄 2) < 0 := by
    rw [coneApexCircle_pt, minkQ_pole]; norm_num
  obtain ⟨b, hb⟩ := GammaLinkCircle.exists_linkType_eq_timelike hp
  rw [hb, coneAngle_coneApexCircle]
  cases b
  · exact pair_comm _ _
  · rfl

theorem finrank_massSub : finrank ℝ (massSub F) = m + 1 := by
  rw [F.finrank_leaf, finrank_span_singleton (raySphere_ne_zero _), add_comm]

/-- **Massive particles, or strings, in every dimension**: a locally finite family of time-like affine subspaces `x i + F i (ℝ (1, 0) × ℝᵐ)` of codimension `2` of
`ℝ^{1,2+m}`, and angles `α i < 2π`, such that the closed wedges of angles `2π − α i` are disjoint. What is left when the interiors of the wedges are removed is a
closed set with faces; the glued space is Hausdorff, and has one and only one structure of singular flat manifold which reads it;
its singular points are exactly those of the edges, and the `i`-th edge is a sheet of time-like type and angle `α i`, with a
neighbourhood of each of its points isomorphic to an open set of the model of this angle. -/
theorem massive_gluing {ι : Type*} (F : ι → Frame 2 m) (α : ι → ℝ) [∀ i, Fact (0 < α i)] (h2 : ∀ i, α i < 2 * π) (x : ι → 𝕄 (2 + m)) :
    letI := fun i => massCharts (F i) (α i); letI Δ := fun i => massDev (F i) (α i)
    (Pairwise fun i j => Disjoint ((Δ i).wedge (x i)) ((Δ j).wedge (x j))) → (LocallyFinite fun i => (Δ i).wedge (x i)) →
      SectorData (wedgeRest x Δ) (wedgeEdges x Δ) (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i)) ∧
      IsConeAlong (wedgeRest x Δ) (wedgeEdges x Δ) (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i)) ∧
      (∃! S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot (wedgeRest x Δ) (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i))),
        IsSectorStr (Λ := wedgeEdges x Δ) S) ∧
      ∀ S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot (wedgeRest x Δ) (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i))),
        IsSectorStr (Λ := wedgeEdges x Δ) S →
          S.toChartStructure.sing = sectorCls _ _ _ '' {y : wedgeRest x Δ | (y : 𝕄 (2 + m)) ∈ wedgeEdges x Δ} ∧
          ∀ i, ∀ y : wedgeRest x Δ, (y : 𝕄 (2 + m)) ∈ (Δ i).edge (x i) →
            HasSheetType m (S := S) (sectorCls _ (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i)) y)
              {.timelike true (α i), .timelike false (α i)} ∧
            ∃ φ : OpenPartialHomeomorph _ (ℂ × massSub (F i)), sectorCls _ (fun i => (Δ i).page (x i)) (fun i => (Δ i).turnAt (x i)) y ∈ φ.source ∧
              (φ (sectorCls _ _ _ y)).1 = 0 ∧ S.toChartStructure.IsIso (Δ i).model.toChartStructure φ := by
  letI := fun i => massCharts (F i) (α i)
  letI Δ := fun i => massDev (F i) (α i)
  intro hd hl
  have hi := fun i => massDev_injOn (F i) (α i) (h2 i)
  have h := sectorData_wedges hi hd hl
  have hc := isConeAlong_wedges hi hd hl
  obtain ⟨h3, h4⟩ := sector_gluing h hc
  refine ⟨h, hc, h3, fun S hS => ⟨(h4 S hS).1, fun i y hy => ?_⟩⟩
  haveI : HasGroupoid (AddCircle (α i)) (gxGroupoid (fixer (massSub (F i))) (Dir (massSub (F i)))) := hasGroupoid_sheetCharts (F i) (coneApexCircle (α i))
  have h5 := (h4 S hS).2 y (mem_iUnion.2 ⟨i, hy⟩) (massSub (F i)) (finrank_massSub (F i)) (AddCircle (α i)) _ _ inferInstance
    (coneApexCircle (α i)).isCircle (Δ i) (isConeAt_wedges hi hd hl hy)
  refine ⟨?_, h5.2⟩
  have h6 : sheetClass (finrank_massSub (F i)) (coneApexCircle (α i)).isCircle = {.timelike true (α i), .timelike false (α i)} :=
    (sheetClass_line (F i) (coneApexCircle (α i))).trans (massCircle_antiClass (α i))
  rw [← h6]; exact h5.1

/-! ### One wedge: `𝔼_α × ℝᵐ` -/

omit hα in
/-- An isomorphism which is defined everywhere and is a homeomorphism. -/
theorem isIso_of_eq_homeo {G X N N' : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [TopologicalSpace N] [TopologicalSpace N'] {A : SingularChartStructure G X N} {B : SingularChartStructure G X N'} {Ψ : N ≃ₜ N'} {e : OpenPartialHomeomorph N N'}
    (he : A.IsIso B e) (h1 : ∀ q, q ∈ e.source) (h2 : ∀ q, Ψ q = e q) : A.IsIso B Ψ.toOpenPartialHomeomorph :=
  SingularChartStructure.isIso_of_eventually_eq fun q _ => ⟨e, h1 q, Eventually.of_forall h2, he⟩

/-- **The model along `ℝ (1, 0) × ℝᵐ` over the circle of angle `α` is `𝔼_α × ℝᵐ`**, `α ≠ 2π`. -/
theorem exists_model_homeo (h2 : α ≠ 2 * π) : letI := massCharts (Frame.std 2 m) α
    ∃ Ψ : (ℂ × massSub (Frame.std 2 m)) ≃ₜ MassModel α × 𝔼 m,
      (massDev (Frame.std 2 m) α).model.toChartStructure.IsIso (stringStructure hα.out m).toChartStructure Ψ.toOpenPartialHomeomorph := by
  letI := BTZType.coneStructure hα.out
  haveI := locallyConnectedSpace_massModel hα.out
  letI i0 := sheetCharts (Frame.std 2 0) (coneApexCircle α)
  letI im := sheetCharts (Frame.std 2 m) (coneApexCircle α)
  letI S₀ : SingularGXStructure (𝐈 2) (𝕄 2) (ℂ × (Frame.std 2 0).leaf (ℝ ∙ (((coneApexCircle α).pt : HS 2) : 𝕄 2))) :=
    (lineSheetDev (Frame.std 2 0) (coneApexCircle α) (coneApexDevData α)).model
  have hs : FlatCones.massAxis α = Sing (𝐈 2) (𝕄 2) (MassModel α) := FlatCones.massKStructure_sing hα.out h2
  have hk : FlatCones.massKStructure hα.out = FlatCones.kStructure (MassModel α) := FlatCones.markedStructure_eq _ _ hs
  set R := FlatCones.coneApexReading α
  have h1 := (R.isIso_toMass hα.out).symm
  rw [hk] at h1
  obtain ⟨B, hB1, hB2⟩ := exists_bridge (coneApexDevData α)
  set x : MassModel α := R.toMass hα.out (B.symm (0, 0)) with hx
  have h0 : (B ((R.toMass hα.out).toOpenPartialHomeomorph.symm x)).1 = 0 := by
    show (B ((R.toMass hα.out).symm x)).1 = 0
    rw [hx, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  have hxs : x ∈ Sing (𝐈 2) (𝕄 2) (MassModel α) := by
    have h3 := (h1.1 x trivial).1 ((hB1 _).1 h0)
    exact h3
  have h4 := (isIso_bridge_iff (coneApexDevData α) hxs hB1 hB2 (φ := (R.toMass hα.out).toOpenPartialHomeomorph.symm) trivial h0).1 h1
  obtain ⟨J, -, hJ⟩ := exists_line_prod (coneApexDevData α) m
  have h5 := (isIso_prod_refl (Frame.std 2 m) (S₂ := S₀) h4).trans (isIso_of_isAEMorphismOf hJ)
  refine ⟨((((R.toMass hα.out).symm.trans B).prodCongr (Homeomorph.refl (𝔼 m))).trans J).symm, ?_⟩
  exact isIso_of_eq_homeo h5.symm (fun q => by simp; exact mem_univ q) fun _ => rfl

/-- **One massive particle**: the wedge of angle `2π − α` with edge `x + ℝ (1, 0) × ℝᵐ` is removed from `ℝ^{1,2+m}`, `0 < α < 2π`, and its two faces
are glued by the rotation of angle `α` about the edge; the result is isomorphic to `𝔼_α × ℝᵐ`. -/
theorem exists_one_wedge (h2 : α < 2 * π) (x : 𝕄 (2 + m)) : letI := massCharts (Frame.std 2 m) α; letI Δ := massDev (Frame.std 2 m) α
    SectorData (Δ.sector x) (Δ.edge x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x) ∧
    (∃! S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot (Δ.sector x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x)),
      IsSectorStr (Λ := Δ.edge x) S) ∧
    ∀ S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot (Δ.sector x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x)),
      IsSectorStr (Λ := Δ.edge x) S →
        ∃ Ψ : SectorQuot (Δ.sector x) (fun _ : Unit => Δ.page x) (fun _ : Unit => Δ.turnAt x) ≃ₜ MassModel α × 𝔼 m,
          S.toChartStructure.IsIso (stringStructure hα.out m).toChartStructure Ψ.toOpenPartialHomeomorph := by
  letI := massCharts (Frame.std 2 m) α
  haveI : HasGroupoid (AddCircle α) (gxGroupoid (fixer (massSub (Frame.std 2 m))) (Dir (massSub (Frame.std 2 m)))) :=
    hasGroupoid_sheetCharts (Frame.std 2 m) (coneApexCircle α)
  have hi := massDev_injOn (Frame.std 2 m) α h2
  obtain ⟨h3, h4⟩ := exists_one_sector x hi
  refine ⟨sectorData_one x hi, h3, fun S hS => ?_⟩
  obtain ⟨Φ, hΦ⟩ := h4 S hS
  obtain ⟨Ψ, hΨ⟩ := exists_model_homeo (m := m) α h2.ne
  exact ⟨Φ.symm.trans Ψ, isIso_of_eq_homeo (hΦ.symm.trans hΨ) (fun q => by simp) fun _ => rfl⟩

/-! ### Two massive particles which do not meet -/

/-- `massSub` after a change of frame. -/
theorem massSub_comp_extend (A : lorentz 2) {σ : HS 2} {c : ℝ} (hc : c ≠ 0) (h : A.1 (HS.pole 2 : HS 2) = c • (σ : 𝕄 2)) :
    massSub (F.comp (F.extend A)) = F.leaf (ℝ ∙ (σ : 𝕄 2)) := by
  ext v
  obtain ⟨⟨a, b⟩, rfl⟩ := (F.comp (F.extend A)).exists_apply_eq v
  rw [Frame.apply_mem_leaf, Frame.comp_apply, F.extend_apply, F.apply_mem_leaf, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * c, by rw [mul_smul, ← h]; exact (map_smul A.1 t _).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t * c⁻¹, A.1.injective ?_⟩
    have h1 : A.1 ((t * c⁻¹) • ((HS.pole 2 : HS 2) : 𝕄 2)) = (t * c⁻¹) • A.1 (HS.pole 2 : HS 2) := map_smul A.1 _ _
    rw [h1, h, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]; exact ht

/-- **A frame along a time-like subspace of codimension `2`, with a given page**: for `n` unit, orthogonal to `P`, and an angle `φ`, there is a frame
along `P` whose page of angle `φ` is the one of `n`. -/
theorem exists_frame_dir {P : Submodule ℝ (𝕄 (2 + m))} (hP : finrank ℝ P = m + 1) (ht : IsTimelike P) {n : 𝕄 (2 + m)}
    (hn : n ∈ minkOrth P) (h1 : 𝐐 n = 1) (φ : ℝ) : ∃ F : Frame 2 m, massSub F = P ∧ F (coneApexDir φ, 0) = n := by
  obtain ⟨⟨F, p, hFp⟩⟩ := nonempty_reading hP
  -- the ray of `P` is time-like: up to its sign it is in the orbit of the pole
  have hp : 𝐐 (p : 𝕄 2) < 0 := by
    rw [← hFp, F.isTimelike_leaf_iff] at ht
    obtain ⟨v, hv, h⟩ := ht
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [Causal.Flat.minkQ_smul] at h
    by_contra hcon
    have := mul_nonneg (sq_nonneg c) (not_lt.1 hcon)
    linarith
  obtain ⟨A, c, hc, hA⟩ : ∃ (A : lorentz 2) (c : ℝ), c ≠ 0 ∧ A.1 (HS.pole 2 : HS 2) = c • (p : 𝕄 2) := by
    by_cases h0 : 0 < (p : 𝕄 2).1
    · obtain ⟨A, -, hA⟩ := HS.exists_smul_pole le_rfl (σ := p) ⟨h0, hp⟩
      obtain ⟨c, hc, h⟩ := linRaySmul_eq_iff.1 hA
      exact ⟨A, c, hc.ne', h⟩
    · have hp' : -p ∈ HS.piece 2 .hypPlus := by
        refine ⟨?_, by rw [coe_neg_hs, Causal.Flat.minkQ_neg]; exact hp⟩
        rw [coe_neg_hs]
        have h2 := Causal.Flat.minkQ_lt_zero_iff.1 hp
        have h3 : (p : 𝕄 2).1 ≠ 0 := fun h => by rw [h] at h2; nlinarith [sq_nonneg ‖(p : 𝕄 2).2‖]
        have h4 := lt_of_le_of_ne (not_lt.1 h0) h3
        show 0 < -(p : 𝕄 2).1
        linarith
      obtain ⟨A, -, hA⟩ := HS.exists_smul_pole le_rfl hp'
      obtain ⟨c, hc, h⟩ := linRaySmul_eq_iff.1 hA
      exact ⟨A, -c, neg_ne_zero.2 hc.ne', by rw [neg_smul, ← smul_neg]; exact h⟩
  set F' := F.comp (F.extend A) with hF'
  have hF'P : massSub F' = P := by rw [hF', massSub_comp_extend F A hc hA, hFp]
  -- `n` is a page of this frame
  obtain ⟨⟨a, b⟩, rfl⟩ := F'.exists_apply_eq n
  rw [← hF'P, F'.apply_mem_minkOrth_leaf] at hn
  obtain ⟨ha, hb⟩ := hn
  dsimp only at ha hb
  subst hb
  have ha1 : a.1 = 0 := by
    have := Causal.Flat.mem_minkOrth_span_singleton.1 ha
    simpa [Causal.Flat.minkB, HS.pole] using this
  have hn2 : ‖a.2‖ = 1 := by
    rw [F'.minkQ_apply, norm_zero] at h1
    have h2 : ‖a.2‖ ^ 2 = 1 := by
      have : 𝐐 a = ‖a.2‖ ^ 2 - a.1 ^ 2 := by simp [Causal.Flat.minkQ]; ring
      rw [ha1] at this; linarith [this]
    have := norm_nonneg a.2; nlinarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ, a = coneApexDir ψ := by
    set z : ℂ := massRepr.symm a.2 with hz
    have hz1 : ‖z‖ = 1 := by rw [hz, LinearIsometryEquiv.norm_map, hn2]
    refine ⟨z.arg, Prod.ext ha1 ?_⟩
    have h3 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1, Complex.ofReal_one, one_mul] at h3
    rw [coneApexDir_snd, h3, hz, LinearIsometryEquiv.apply_symm_apply]
  -- a rotation takes the page `φ` to it
  set ρ : lorentz 2 := ((coneApexRot (ψ - φ) : GammaP (HS.pole 2)) : lorentz 2) with hρ
  refine ⟨F'.comp (F'.extend ρ), ?_, ?_⟩
  · rw [massSub_comp_extend F' ρ one_ne_zero (σ := HS.pole 2) (by rw [one_smul]; exact (coneApexRot (ψ - φ)).2)]
    exact hF'P
  · rw [Frame.comp_apply, F'.extend_apply, hρ, coneApexRot_apply, hψ]; congr 2; congr 1; ring

/-- **Two disjoint time-like subspaces are separated by a slab**: if `x₁ + P₁` and `x₂ + P₂` do not meet, `P₁`, `P₂` time-like, there is a unit vector `n`
orthogonal to both which is larger on the second one than on the first one. -/
theorem exists_slab {d : ℕ} {P₁ P₂ : Submodule ℝ (𝕄 d)} (t₁ : IsTimelike P₁) {x₁ x₂ : 𝕄 d}
    (hd : ∀ v₁ ∈ P₁, ∀ v₂ ∈ P₂, x₁ + v₁ ≠ x₂ + v₂) :
    ∃ n : 𝕄 d, n ∈ minkOrth P₁ ∧ n ∈ minkOrth P₂ ∧ 𝐐 n = 1 ∧ 𝐁 x₁ n < 𝐁 x₂ n := by
  obtain ⟨t, ht, hq⟩ := t₁
  have htK : t ∈ P₁ ⊔ P₂ := Submodule.mem_sup_left ht
  have hc := Causal.Flat.isCompl_minkOrth_of_timelike htK hq
  obtain ⟨k, hk, n', hn', hkn⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : x₂ - x₁ ∈ (P₁ ⊔ P₂) ⊔ minkOrth (P₁ ⊔ P₂))
  have h0 : n' ≠ 0 := by
    rintro rfl
    obtain ⟨v₁, h1, v₂, h2, h3⟩ := Submodule.mem_sup.1 hk
    refine hd v₁ h1 (-v₂) (P₂.neg_mem h2) ?_
    rw [add_zero, ← h3] at hkn
    rw [← sub_eq_zero, show x₁ + v₁ - (x₂ + -v₂) = (v₁ + v₂) - (x₂ - x₁) by abel, hkn, sub_self]
  have hn := Causal.Flat.mem_minkOrth.1 hn'
  have hpos : 0 < 𝐐 n' := Causal.Flat.minkQ_pos_of_orth_timelike hq (hn t htK) h0
  have hs := Real.sqrt_pos.2 hpos
  have hm : ∀ {K : Submodule ℝ (𝕄 d)}, K ≤ P₁ ⊔ P₂ → (√(𝐐 n'))⁻¹ • n' ∈ minkOrth K := fun hK =>
    (minkOrth _).smul_mem _ (Causal.Flat.minkOrth_antitone hK hn')
  refine ⟨(√(𝐐 n'))⁻¹ • n', hm le_sup_left, hm le_sup_right, ?_, ?_⟩
  · rw [Causal.Flat.minkQ_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · have h4 : 𝐁 (x₂ - x₁) n' = 𝐐 n' := by
      rw [← hkn, Causal.Flat.minkB_add_left, hn k hk, zero_add, Causal.Flat.minkB_self]
    rw [Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right]
    rw [Causal.Flat.minkB_sub_left] at h4
    exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hs)

/-- **The wedges of two massive particles which do not meet**: `x i + P i` are two disjoint time-like affine subspaces of codimension `2` of `ℝ^{1,2+m}`, of any
directions, and `π ≤ α i < 2π`. There are frames along them such that the closed wedges of angles `2π − α i` are on the two sides of a slab, so are disjoint. -/
theorem exists_two_frames {P : Bool → Submodule ℝ (𝕄 (2 + m))} (hP : ∀ i, finrank ℝ (P i) = m + 1) (ht : ∀ i, IsTimelike (P i))
    {x : Bool → 𝕄 (2 + m)} (hd : ∀ v₁ ∈ P false, ∀ v₂ ∈ P true, x false + v₁ ≠ x true + v₂) (α : Bool → ℝ) [∀ i, Fact (0 < α i)]
    (h1 : ∀ i, π ≤ α i) (h2 : ∀ i, α i < 2 * π) :
    ∃ F : Bool → Frame 2 m, (∀ i, massSub (F i) = P i) ∧
      (letI := fun i => massCharts (F i) (α i); letI Δ := fun i => massDev (F i) (α i)
      (Pairwise fun i j => Disjoint ((Δ i).wedge (x i)) ((Δ j).wedge (x j))) ∧
      ∃ n : 𝕄 (2 + m), 𝐐 n = 1 ∧ (∀ i, n ∈ minkOrth (P i)) ∧ 𝐁 (x false) n < 𝐁 (x true) n ∧
        (Δ false).wedge (x false) ⊆ {y | 𝐁 y n ≤ 𝐁 (x false) n} ∧ (Δ true).wedge (x true) ⊆ {y | 𝐁 (x true) n ≤ 𝐁 y n}) := by
  obtain ⟨n, hn1, hn2, hq, hlt⟩ := exists_slab (ht false) hd
  obtain ⟨F₁, h3, h4⟩ := exists_frame_dir (hP false) (ht false) hn1 hq (α false / 2)
  obtain ⟨F₂, h5, h6⟩ := exists_frame_dir (hP true) (ht true) ((minkOrth _).neg_mem hn2) (by rw [Causal.Flat.minkQ_neg]; exact hq) (α true / 2)
  have hw1 : letI := massCharts F₁ (α false); (massDev F₁ (α false)).wedge (x false) ⊆ {y | 𝐁 y n ≤ 𝐁 (x false) n} := fun y hy => by
    have := massDev_wedge_subset F₁ (α false) (h1 false) (h2 false) _ hy
    rw [mem_setOf_eq, h4, Causal.Flat.minkB_sub_left] at this
    show 𝐁 y n ≤ 𝐁 (x false) n
    linarith
  have hw2 : letI := massCharts F₂ (α true); (massDev F₂ (α true)).wedge (x true) ⊆ {y | 𝐁 (x true) n ≤ 𝐁 y n} := fun y hy => by
    have := massDev_wedge_subset F₂ (α true) (h1 true) (h2 true) _ hy
    rw [mem_setOf_eq, h6, Causal.Flat.minkB_neg_right, Causal.Flat.minkB_sub_left] at this
    show 𝐁 (x true) n ≤ 𝐁 y n
    linarith
  have hdis : letI := massCharts F₁ (α false); letI := massCharts F₂ (α true)
      Disjoint ((massDev F₁ (α false)).wedge (x false)) ((massDev F₂ (α true)).wedge (x true)) :=
    disjoint_left.2 fun y hy hy' => absurd (hlt.trans_le ((hw2 hy').trans (hw1 hy))) (lt_irrefl _)
  refine ⟨fun i => match i with | false => F₁ | true => F₂, Bool.forall_bool.2 ⟨h3, h5⟩, ?_, n, hq, Bool.forall_bool.2 ⟨hn1, hn2⟩, hlt, hw1, hw2⟩
  intro i j hij
  cases i <;> cases j
  · exact absurd rfl hij
  · exact hdis
  · exact hdis.symm
  · exact absurd rfl hij

/-- **Two massive particles which do not meet**, in every dimension and at every relative speed. Let `x i + P i` be two disjoint time-like affine subspaces
of codimension `2` of `ℝ^{1,2+m}` and let `π ≤ α i < 2π`. There is a closed set `F` with faces, two pairs of them, glued by isometries which fix the two subspaces (`F` is what is left when two
wedges of angles `2π − α i` are removed, `exists_two_frames`), which contains an open slab between them, and the glued space is a Hausdorff singular flat spacetime, in one and only one way; it is
singular exactly along the two subspaces, which are sheets of time-like type, of angles `α false` and `α true`. -/
theorem exists_two_particles {P : Bool → Submodule ℝ (𝕄 (2 + m))} (hP : ∀ i, finrank ℝ (P i) = m + 1) (ht : ∀ i, IsTimelike (P i))
    {x : Bool → 𝕄 (2 + m)} (hd : ∀ v₁ ∈ P false, ∀ v₂ ∈ P true, x false + v₁ ≠ x true + v₂) {α : Bool → ℝ}
    (h1 : ∀ i, π ≤ α i) (h2 : ∀ i, α i < 2 * π) :
    ∃ (F : Set (𝕄 (2 + m))) (Q : Bool → Set (𝕄 (2 + m))) (σ : Bool → 𝐈 (2 + m)),
      SectorData F (⋃ i, {y | y - x i ∈ P i}) Q σ ∧
      (∃ n : 𝕄 (2 + m), 𝐐 n = 1 ∧ (∀ i, n ∈ minkOrth (P i)) ∧ 𝐁 (x false) n < 𝐁 (x true) n ∧
        {y | 𝐁 (x false) n < 𝐁 y n ∧ 𝐁 y n < 𝐁 (x true) n} ⊆ F) ∧
      T2Space (SectorQuot F Q σ) ∧ SecondCountableTopology (SectorQuot F Q σ) ∧
      (∃! S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot F Q σ), IsSectorStr (Λ := ⋃ i, {y | y - x i ∈ P i}) S) ∧
      ∀ S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot F Q σ), IsSectorStr (Λ := ⋃ i, {y | y - x i ∈ P i}) S →
        S.toChartStructure.sing = sectorCls F Q σ '' {y : F | ∃ i, (y : 𝕄 (2 + m)) - x i ∈ P i} ∧
        ∀ i, ∀ y : F, (y : 𝕄 (2 + m)) - x i ∈ P i →
          HasSheetType m (S := S) (sectorCls F Q σ y) {.timelike true (α i), .timelike false (α i)} := by
  haveI : ∀ i, Fact (0 < α i) := fun i => ⟨Real.pi_pos.trans_le (h1 i)⟩
  obtain ⟨F, hF, hw, n, hq, hn, hlt, hw1, hw2⟩ := exists_two_frames hP ht hd α h1 h2
  obtain rfl : P = fun i => massSub (F i) := funext fun i => (hF i).symm
  letI := fun i => massCharts (F i) (α i)
  obtain ⟨h3, -, h4, h5⟩ := massive_gluing F α h2 x hw (locallyFinite_of_finite _)
  obtain ⟨h6, -, -, h7⟩ := h3.t2Space
  refine ⟨_, _, _, h3, ⟨n, hq, hn, hlt, fun y hy => mem_iInter.2 (Bool.forall_bool.2 ⟨?_, ?_⟩)⟩, h6, h7 inferInstance, h4, fun S hS => ⟨?_, fun i y hy => ?_⟩⟩
  · by_contra hcon
    exact absurd (hw1 (SheetDev.compl_sector_subset_wedge hcon)) (not_le.2 hy.1)
  · by_contra hcon
    exact absurd (hw2 (SheetDev.compl_sector_subset_wedge hcon)) (not_le.2 hy.2)
  · refine ((h5 S hS).1).trans (congrArg _ (ext fun y => ?_))
    exact mem_iUnion
  · exact ((h5 S hS).2 i y hy).1

/-- **Two particles of `ℝ^{1,2}`**, of angles in `[π, 2π[`: two time-like lines `x i + ℝ u i`, parallel or not, which do not meet. -/
theorem exists_two_lines {u x : Bool → 𝕄 2} (hu : ∀ i, 𝐐 (u i) < 0) (hd : ∀ s t : ℝ, x false + s • u false ≠ x true + t • u true)
    {α : Bool → ℝ} (h1 : ∀ i, π ≤ α i) (h2 : ∀ i, α i < 2 * π) :
    ∃ (F : Set (𝕄 2)) (Q : Bool → Set (𝕄 2)) (σ : Bool → 𝐈 2), SectorData F (⋃ i, {y | y - x i ∈ ℝ ∙ u i}) Q σ ∧
      T2Space (SectorQuot F Q σ) ∧ SecondCountableTopology (SectorQuot F Q σ) ∧
      (∃! S : SingularGXStructure (𝐈 2) (𝕄 2) (SectorQuot F Q σ), IsSectorStr (Λ := ⋃ i, {y | y - x i ∈ ℝ ∙ u i}) S) ∧
      ∀ S : SingularGXStructure (𝐈 2) (𝕄 2) (SectorQuot F Q σ), IsSectorStr (Λ := ⋃ i, {y | y - x i ∈ ℝ ∙ u i}) S →
        S.toChartStructure.sing = sectorCls F Q σ '' {y : F | ∃ i, (y : 𝕄 2) - x i ∈ ℝ ∙ u i} ∧
        ∀ i, ∀ y : F, (y : 𝕄 2) - x i ∈ ℝ ∙ u i →
          letI := S; (FlatCones.kStructure (SectorQuot F Q σ)).HasLineClass (sectorCls F Q σ y) {.timelike true (α i), .timelike false (α i)} := by
  have h0 : ∀ i, u i ≠ 0 := fun i h => by
    have := hu i; rw [h] at this; simp [Causal.Flat.minkQ] at this
  obtain ⟨F, Q, σ, h3, -, h4, h5, h6, h7⟩ := exists_two_particles (m := 0) (P := fun i => ℝ ∙ u i) (x := x)
    (fun i => by rw [finrank_span_singleton (h0 i)]) (fun i => ⟨u i, Submodule.mem_span_singleton_self _, hu i⟩)
    (fun v₁ hv₁ v₂ hv₂ => by
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hv₁
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv₂
      exact hd s t) h1 h2
  refine ⟨F, Q, σ, h3, h4, h5, h6, fun S hS => ⟨(h7 S hS).1, fun i y hy => ?_⟩⟩
  have h8 := (h7 S hS).2 i y hy
  letI := S
  haveI := h4
  exact (hasSheetType_iff_hasLineClass h8.1 _).1 h8

/-- Two lines in two parallel planes, of velocities `v false`, `v true` of modulus less than `1`, equal or not, satisfy the hypotheses of `exists_two_lines`:
two particles at rest with respect to each other, or in relative motion. -/
theorem lines_in_planes {v ℓ : Bool → ℝ} (hv : ∀ i, |v i| < 1) (hℓ : ℓ false ≠ ℓ true) :
    let u : Bool → 𝕄 2 := fun i => (1, !₂[v i, 0]); let x : Bool → 𝕄 2 := fun i => (0, !₂[0, ℓ i])
    (∀ i, 𝐐 (u i) < 0) ∧ ∀ s t : ℝ, x false + s • u false ≠ x true + t • u true := by
  refine ⟨fun i => ?_, fun s t h => hℓ ?_⟩
  · have := (sq_lt_one_iff_abs_lt_one (v i)).2 (hv i)
    rw [Causal.Flat.minkQ_lt_zero_iff, EuclideanSpace.norm_sq_eq]
    simpa [Fin.sum_univ_two] using this
  · have h1 := congrArg (fun p : 𝕄 2 => p.2 1) h
    simpa using h1

end Massive

end GX.Leaf
