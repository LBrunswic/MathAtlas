import GX.BTZ.EGeZeroCausality
import GX.BTZ.BluntSpear
import GX.Topology.PortlyExamples

/-!
# btz § 2.1: spear neighbourhoods in an `𝔼_{≥0}`-manifold, blunt spear neighbourhoods in an `𝔼_{>0}`-manifold

Target `T-btz-egezero-spear-definitions` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`, l.611–630. **0 `sorry`**, standard
axioms. Rows:

* **`btzdef:spear_neighborhood`** — l.611–620, its head and shaft corrected (DEC-116 (c), DEC-361): `IsSpearNbhd`; its consequences in one statement, `IsSpearNbhd.structure_eq`.
* **`btzdef:blunt_spear_neighborhood`** — l.621–629 (DEC-361): `IsBluntSpearNbhd`, `isBluntSpearNbhd_iff`, `existsUnique_spear`.

> Let $M$ be a $\mass{\geq0}$-manifold and let $\Delta$ be a BTZ-line. A spear neighborhood around $\Delta$ of vertex $p\in \Delta$ and
> radius $R>0$ is a neighborhood of $]p,+\infty[$ such that there exists a singular $\mass{}$-isomorphism $\phi: \U\rightarrow
> \V\subset \mass{0}$ with $\phi(p)=(-2R,0,0),\quad \V:= J^+(\phi(p)) \cap \{\r\leq R\}\subset \mass{0}$. The boundary of $\U$ is the
> union of the light cone $\phi^{-1}(\{\r = 2(\tau-R),\r<R\})$ and a half-tube $\phi^{-1}(\{\r=R, \tau\geq 0\})$. The former is called
> the head and the latter the shaft of $\U$. (l.611–617)
>
> Let $M^*$ be a $\mass{>0}$-manifold. A blunt spear neighborhood of radius $R>0$ in $M^*$ is a subset $\U$ whose interior is dense and
> locally connected in $\U$ such that there exists a singular $\mass{}$-isomorphism $\phi: \U^*\rightarrow \V^*\subset \mass{0}$ with
> $\V^*:= \reg(J^+(p) \cap \{\r\leq R\})\subset \reg(\mass{0})$ for some $p \in \sing(\mass{0})$. Such a $\V^*$ is the regular part of a
> unique spear $\V$ in $\mass{0}$, the head and the shaft of $\V^*$ are respectively the head and the shaft of $\V$. (l.622–628)

## Hypothesis checklist

| paper | here |
|---|---|
| `M` an `𝔼_{≥0}`-manifold, massive particles included | ✓ `GX.EGeZeroBridge.IsSpacetime C`, `C` its causality; not asked connected, nor globally hyperbolic |
| `M*` an `𝔼_{>0}`-manifold | ✓ `GX.BTZType.IsEManifold M {β \| 0 < β}` |
| `Δ` a BTZ line, `p ∈ Δ`, `R > 0` | ✓ `IsBTZLine`: a component of `sing(M)` (l.273) through a point of type `0` |
| « a neighborhood of `]p,+∞[` » | ✓ a field, `]p,+∞[` being the points `q ≠ p` of `Δ` with `p ≤ q` (`openRay`); it is `φ⁻¹{(t,0,0) : t > v}` (`openRay_eq`); a theorem for a chart in a causal `M` (`openRay_subset`) |
| « singular `𝕄`-isomorphism `φ : U → V` » | ✓ `IsSingIso`: the words of l.263 for a homeomorphism `U → V`, `U ⊆ M` and `V ⊆ 𝔼₀` being subsets, not open; the same as an a.e. morphism for the induced structures (`isSingIso_iff_induced`) |
| `V = J⁺(φ(p)) ∩ {r ≤ R}` | ✓ `spear_eq` |
| `φ(p) = (−2R,0,0)`; head `r = 2(τ−R)`, `r < R`; shaft `r = R`, `τ ≥ 0` | ⚠ corrected, DEC-116 (c): `φ(p) = (v,0,0)`, head `r = 2(τ−v)`, `r ≤ R`, shaft `r = R`, `τ ≥ v+R/2`. See below |
| « The boundary of `U` is the union » of the head and the shaft | ✓ a field (as DEC-125 (a) for gx); it says: `U` is closed and its interior is `φ⁻¹` of that of `V` (`frontier_eq_iff`); a theorem for a chart in a globally hyperbolic `M` (`isClosed_img`) |
| « The former is called the head […] of `U` » | ✓ `head_shaft_unique`: the head, the shaft and `R` do not depend on `φ` |
| « whose interior is dense and locally connected in `U` » | ✓ a field; it follows from the isomorphism (`isBluntSpearNbhd_iff`) |
| `U*` (l.625) | ✓ `reg_{>0}(U)`, the star of l.596; it is `U` (`inter_regType_eq`). Not `reg(U)`, the other sense of OQ-143 (a), which excludes a massive point on the rim `r = R` of the head (see SCOPE) |
| `V* = reg(J⁺(p) ∩ {r ≤ R})`, « for some `p ∈ sing(𝔼₀)` » | ✓ `bspear v R`, the points of `V` in `reg(𝔼₀)`, those of its boundary included, since `V*` has a head and a shaft (l.628); `sing(𝔼₀)` is the set of the `(v,0,0)` (`sing_eq_range_vertex`) |
| « the regular part of a unique spear », head and shaft of `V*` | ✓ `existsUnique_spear`; `bhead`, `bshaft` |

**The printed formulas of l.616–617.** The vertex fixes the head and the shaft. The printed vertex is `v = −2R`; its head is `r = 2(τ+2R)` and its
shaft `τ ≥ −3R/2` (`frontier_printed_vertex`). The printed head is the right one for `v = R` only (`printedHead_eq_iff`), the printed shaft for
`v = −R/2` only (`printedShaft_eq_iff`), and the two together bound no spear of radius `R` (`frontier_ne_printed`). As `v` can be prescribed
(`isSpearNbhd_iff_vertex`), the definition is the one with the printed vertex, and its true head and shaft; it is also the one with `v = −R/2`,
the vertex of the proof of l.725–736, for which the printed shaft is right and the head is `r = 2(τ + R/2)`. With `r < R` or `r ≤ R` in the
head the union is the same (`head_lt_union_shaft`).

**Existence.** `isSpearNbhd_of_chart`: in a globally hyperbolic `M`, the image of a spear by a chart defined on an open neighbourhood of it is a
spear neighbourhood. `isBluntSpearNbhd_of_chart`, the same for blunt spears; `isBluntSpearNbhd_regType`: the regular part of a spear neighbourhood
given by a chart is a blunt one of `reg_{>0}(M)`. `exists_instance`: `𝔼_α ⊔ 𝔼₀`, a massive particle and a BTZ line. `pastHalf_no_spearNbhd`:
none in `{τ < 0}` (l.630).

## SCOPE (disclosed)

* That the clauses « neighbourhood of `]p,+∞[` » and « boundary » follow from the others in a globally hyperbolic `M` is proved here for a `φ` whose
  inverse extends to a chart on an open neighbourhood of the spear. It is true for every `φ`, by `GX.EGeZeroExtensions.isOpenEmbedding_of_injOn_reg`: an
  injective a.e. morphism is open, so `φ⁻¹` is a chart on the interior of a spear or of a blunt spear; the proof is in the audit of this file, for
  `T-btz-egezero-add-param`. `φ⁻¹` need not extend to an open neighbourhood of the whole spear: by hand, a massive
  line of angle `> π` can meet `U` in one point of the rim `r = R` of the head, and nowhere else.
* The manifold of `exists_instance` is not connected.
* The lemmas on spears (l.635, l.685, l.693) are not here. The definitions of `GX.E0Spear`, `GX.E0BluntSpear`, for the charted spaces on `𝕄 ⊕ 𝔼₀`,
  are for another class and are not compared; the spears of `𝔼₀` are the same sets. They ask that `φ⁻¹` extends to an open neighbourhood of the spear,
  which is not printed: it is the hypothesis of `isSpearNbhd_of_chart`, so a statement that gives a spear neighbourhood is stronger in that form.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `51cbb004`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroSpears

open EGeZeroBridge EGeZeroCausality IsomFamily SingSubmanifold

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v

attribute [local instance] causalStr

/-! ## 1. The spears of `𝔼₀` -/

section Model

/-- **`𝔼₀`**, the model of the BTZ points. -/
abbrev Mod0 : Type := EAll none

/-- The printed coordinates `(τ, r e^{iθ})` of `𝔼₀`. -/
noncomputable abbrev co : Mod0 ≃ₜ E0 := E0.toPaper

/-- The point `(τ, r) = (v, 0)` of the BTZ line of `𝔼₀`. -/
noncomputable def vertex (v : ℝ) : Mod0 := co.symm (v, 0)

/-- **The spear `J⁺((v, 0, 0)) ∩ {r ≤ R}` of `𝔼₀`** (`spear_eq`). -/
def spear (v R : ℝ) : Set Mod0 := co ⁻¹' E0Spear.spear v R

/-- The head of the spear, `{r = 2(τ − v), r ≤ R}` (`mem_head_iff`). -/
def head (v R : ℝ) : Set Mod0 := co ⁻¹' E0Spear.spearHead v R

/-- The shaft of the spear, `{r = R, τ ≥ v + R/2}`. -/
def shaft (v R : ℝ) : Set Mod0 := co ⁻¹' E0Spear.spearShaft v R

/-- **The blunt spear `reg(J⁺((v, 0, 0)) ∩ {r ≤ R})`** (`BTZ_1.tex:626`). -/
def bspear (v R : ℝ) : Set Mod0 := spear v R ∩ Reg 𝐆 𝐗 Mod0

/-- The head of a blunt spear: that of the spear, without its vertex. -/
def bhead (v R : ℝ) : Set Mod0 := head v R ∩ Reg 𝐆 𝐗 Mod0

/-- The shaft of a blunt spear: that of the spear. -/
def bshaft (v R : ℝ) : Set Mod0 := shaft v R ∩ Reg 𝐆 𝐗 Mod0

@[simp] theorem co_vertex (v : ℝ) : co (vertex v) = (v, 0) := co.apply_symm_apply _

theorem mem_reg_iff0 {x : Mod0} : x ∈ Reg 𝐆 𝐗 Mod0 ↔ (co x).2 ≠ 0 := E0.mem_reg_iff_toPaper x

theorem mem_sing_iff0 {x : Mod0} : x ∈ Sing 𝐆 𝐗 Mod0 ↔ (co x).2 = 0 := by
  show ¬ x ∈ Reg 𝐆 𝐗 Mod0 ↔ _
  rw [mem_reg_iff0, not_not]

/-- `sing(𝔼₀)` is the set of the vertices. -/
theorem sing_eq_range_vertex : Sing 𝐆 𝐗 Mod0 = range vertex := by
  ext x
  rw [mem_sing_iff0]
  constructor
  · intro h
    exact ⟨(co x).1, co.injective (by rw [co_vertex]; exact Prod.ext rfl h.symm)⟩
  · rintro ⟨v, rfl⟩; rw [co_vertex]

/-- The spear is the printed set `J⁺(φ(p)) ∩ {r ≤ R}`, `φ(p) = (v, 0, 0)`. -/
theorem spear_eq (v R : ℝ) :
    spear v R = (modelCausality none).Jplus ⊤ {vertex v} ∩ {x | E0.rad (co x) ≤ R} := by
  ext x
  have h : (modelCausality none).le ⊤ (vertex v) x ↔ E0.causality.le ⊤ (v, 0) (co x) := by
    rw [(isCausalIso_modelIso none).le_top_iff]
    show E0.causality.le ⊤ (co (vertex v)) (co x) ↔ _
    rw [co_vertex]
  rw [spear, mem_preimage, E0Spear.spear_eq_Jplus_inter, mem_inter_iff, mem_inter_iff,
    Causal.Precausality.mem_Jplus_singleton, Causal.Precausality.mem_Jplus_singleton, h]
  exact Iff.rfl

theorem mem_spear {v R : ℝ} {x : Mod0} :
    x ∈ spear v R ↔ E0.rad (co x) ≤ 2 * ((co x).1 - v) ∧ E0.rad (co x) ≤ R := by
  show v ≤ E0.fcoord (co x) ∧ _ ↔ _
  rw [E0.fcoord]
  exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩ Iff.rfl

theorem mem_head_iff {v R : ℝ} {x : Mod0} :
    x ∈ head v R ↔ E0.rad (co x) = 2 * ((co x).1 - v) ∧ E0.rad (co x) ≤ R := by
  show E0.fcoord (co x) = v ∧ _ ↔ _
  rw [E0.fcoord]
  exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩ Iff.rfl

theorem mem_shaft_iff {v R : ℝ} {x : Mod0} :
    x ∈ shaft v R ↔ E0.rad (co x) = R ∧ v + R / 2 ≤ (co x).1 := Iff.rfl

theorem isClosed_spear (v R : ℝ) : IsClosed (spear v R) :=
  (E0Spear.isClosed_spear v R).preimage co.continuous

theorem interior_spear {v R : ℝ} (hR : 0 < R) :
    interior (spear v R) = {x | E0.rad (co x) < 2 * ((co x).1 - v) ∧ E0.rad (co x) < R} := by
  rw [spear, ← co.preimage_interior, E0Spear.interior_spear hR]
  ext x
  show v < E0.fcoord (co x) ∧ _ ↔ _
  rw [E0.fcoord]
  exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩ Iff.rfl

/-- **The boundary of a spear of `𝔼₀` is its head and its shaft.** -/
theorem frontier_spear {v R : ℝ} (hR : 0 < R) : frontier (spear v R) = head v R ∪ shaft v R := by
  rw [spear, ← co.preimage_frontier, E0Spear.frontier_spear hR]; rfl

theorem spear_sdiff {v R : ℝ} (hR : 0 < R) :
    spear v R \ (head v R ∪ shaft v R) = interior (spear v R) := by
  rw [← frontier_spear hR, frontier, (isClosed_spear v R).closure_eq, sdiff_sdiff_right_self]
  exact inter_eq_right.2 interior_subset

theorem head_union_shaft_subset {v R : ℝ} (hR : 0 < R) : head v R ∪ shaft v R ⊆ spear v R := by
  rw [← frontier_spear hR]; exact (isClosed_spear v R).frontier_subset

/-- The point `(t, 0, 0)`, `t ≥ v`, is in the spear. -/
theorem vertex_mem_spear {v R t : ℝ} (hR : 0 ≤ R) (ht : v ≤ t) : vertex t ∈ spear v R := by
  show co (vertex t) ∈ E0Spear.spear v R
  rw [co_vertex]; exact E0Spear.axis_mem_spear hR ht

theorem vertex_mem_interior {v R t : ℝ} (hR : 0 < R) :
    vertex t ∈ interior (spear v R) ↔ v < t := by
  rw [interior_spear hR, mem_setOf_eq, co_vertex]
  simp [E0.rad, hR]

/-- A spear has one vertex and one radius. -/
theorem spear_eq_iff {v v' R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') :
    spear v R = spear v' R' ↔ v = v' ∧ R = R' := by
  constructor
  · intro h
    have h' : E0Spear.spear v R = E0Spear.spear v' R' := co.surjective.preimage_injective h
    exact (E0BluntSpear.bspear_eq_iff hR hR').1 (by
      rw [E0BluntSpear.bspear_eq_spear_diff_axis, E0BluntSpear.bspear_eq_spear_diff_axis, h'])
  · rintro ⟨rfl, rfl⟩; rfl

theorem bspear_eq_preimage (v R : ℝ) : bspear v R = co ⁻¹' E0BluntSpear.bspear v R := by
  rw [E0BluntSpear.bspear_eq_spear_diff_axis]
  ext x
  exact and_congr Iff.rfl (E0.mem_reg_iff_toPaper x)

/-- **« Such a `V*` is the regular part of a unique spear »** (`BTZ_1.tex:628`). -/
theorem existsUnique_spear {v R : ℝ} (hR : 0 < R) :
    ∃! q : ℝ × ℝ, 0 < q.2 ∧ bspear v R = spear q.1 q.2 ∩ Reg 𝐆 𝐗 Mod0 := by
  refine ⟨(v, R), ⟨hR, rfl⟩, ?_⟩
  rintro ⟨v', R'⟩ ⟨h0, h⟩
  have h' : bspear v R = bspear v' R' := h
  rw [bspear_eq_preimage, bspear_eq_preimage] at h'
  obtain ⟨rfl, rfl⟩ := (E0BluntSpear.bspear_eq_iff hR h0).1 (co.surjective.preimage_injective h')
  rfl

/-- A blunt spear is not empty. -/
theorem bspear_nonempty (v : ℝ) {R : ℝ} (hR : 0 < R) : (bspear v R).Nonempty := by
  refine ⟨co.symm (v + R / 2, (R : ℂ)), ?_⟩
  rw [bspear_eq_preimage, mem_preimage, Homeomorph.apply_symm_apply]
  have hr : E0.rad ((v + R / 2, (R : ℂ)) : E0) = R := by
    simp [E0.rad, abs_of_pos hR]
  exact ⟨by rw [E0.fcoord, hr]; simp, by rw [hr]; exact hR, hr.le⟩

/-! ### The printed vertex, head and shaft of `BTZ_1.tex:616–617` -/

/-- The printed head `{r = 2(τ − R), r < R}` (`BTZ_1.tex:617`). -/
def printedHead (R : ℝ) : Set Mod0 := {x | E0.rad (co x) = 2 * ((co x).1 - R) ∧ E0.rad (co x) < R}

/-- The printed shaft `{r = R, τ ≥ 0}` (`BTZ_1.tex:617`). -/
def printedShaft (R : ℝ) : Set Mod0 := {x | E0.rad (co x) = R ∧ 0 ≤ (co x).1}

/-- **The printed vertex** is `(−2R, 0, 0)`, that is `v = −2R`: then the head is `r = 2(τ + 2R)` and
the shaft `τ ≥ −3R/2`. -/
theorem frontier_printed_vertex {R : ℝ} (hR : 0 < R) : frontier (spear (-2 * R) R) =
    {x | E0.rad (co x) = 2 * ((co x).1 + 2 * R) ∧ E0.rad (co x) ≤ R} ∪
      {x | E0.rad (co x) = R ∧ -(3 * R / 2) ≤ (co x).1} := by
  rw [frontier_spear hR]
  ext x
  refine or_congr (mem_head_iff.trans ?_) (mem_shaft_iff.trans ?_)
  · rw [show (co x).1 - -2 * R = (co x).1 + 2 * R by ring]; exact Iff.rfl
  · rw [show -2 * R + R / 2 = -(3 * R / 2) by ring]; exact Iff.rfl

/-- **The printed head** is the head, without its rim `r = R`, of the spear with vertex `(v, 0, 0)` for
`v = R` only. -/
theorem printedHead_eq_iff {v R : ℝ} (hR : 0 < R) :
    printedHead R = head v R ∩ {x | E0.rad (co x) < R} ↔ v = R := by
  constructor
  · intro h
    have h1 : vertex R ∈ printedHead R := by
      show E0.rad (co (vertex R)) = _ ∧ _
      rw [co_vertex]; simp [E0.rad, hR]
    rw [h] at h1
    have h2 := (mem_head_iff.1 h1.1).1
    rw [co_vertex] at h2
    simp [E0.rad] at h2
    linarith
  · rintro rfl
    ext x
    refine ⟨fun h => ⟨mem_head_iff.2 ⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨(mem_head_iff.1 h.1).1, h.2⟩⟩

/-- **The printed shaft** is the shaft of the spear with vertex `(v, 0, 0)` for `v = −R/2` only. -/
theorem printedShaft_eq_iff {v R : ℝ} (hR : 0 < R) : printedShaft R = shaft v R ↔ v = -(R / 2) := by
  have hr : ∀ τ : ℝ, E0.rad (co (co.symm (τ, (R : ℂ)))) = R := fun τ => by
    rw [Homeomorph.apply_symm_apply]; simp [E0.rad, abs_of_pos hR]
  constructor
  · intro h
    have h1 : co.symm (0, (R : ℂ)) ∈ printedShaft R := ⟨hr 0, by rw [Homeomorph.apply_symm_apply]⟩
    have h2 : co.symm (v + R / 2, (R : ℂ)) ∈ shaft v R :=
      mem_shaft_iff.2 ⟨hr _, by rw [Homeomorph.apply_symm_apply]⟩
    rw [h] at h1
    rw [← h] at h2
    have h3 := (mem_shaft_iff.1 h1).2
    have h4 := h2.2
    rw [Homeomorph.apply_symm_apply] at h3 h4
    simp only at h3 h4
    linarith
  · rintro rfl
    ext x
    rw [mem_shaft_iff, neg_add_cancel]; exact Iff.rfl

/-- **The printed head and the printed shaft do not go together**: their union is the boundary of no
spear of radius `R`, whatever its vertex. -/
theorem frontier_ne_printed {R : ℝ} (hR : 0 < R) (v : ℝ) :
    frontier (spear v R) ≠ printedHead R ∪ printedShaft R := by
  intro h
  rw [frontier_spear hR] at h
  have h1 : vertex R ∈ head v R ∪ shaft v R := by
    rw [h]; left
    show E0.rad (co (vertex R)) = _ ∧ _
    rw [co_vertex]; simp [E0.rad, hR]
  have hr : E0.rad (co (co.symm (0, (R : ℂ)))) = R := by
    rw [Homeomorph.apply_symm_apply]; simp [E0.rad, abs_of_pos hR]
  have h2 : co.symm (0, (R : ℂ)) ∈ head v R ∪ shaft v R := by
    rw [h]; right; exact ⟨hr, by rw [Homeomorph.apply_symm_apply]⟩
  have h3 : v = R := by
    rcases h1 with h1 | h1
    · have := (mem_head_iff.1 h1).1
      rw [co_vertex] at this
      simp [E0.rad] at this
      linarith
    · have := (mem_shaft_iff.1 h1).1
      rw [co_vertex] at this
      simp [E0.rad] at this
      linarith
  subst h3
  rcases h2 with h2 | h2
  · have := (mem_head_iff.1 h2).1
    rw [hr, Homeomorph.apply_symm_apply] at this
    simp only at this
    linarith
  · have := (mem_shaft_iff.1 h2).2
    rw [Homeomorph.apply_symm_apply] at this
    simp only at this
    linarith

/-- The rim `r = R` of the head is in the shaft: with `r < R`, as printed, or `r ≤ R` in the head, the
union is the same. -/
theorem head_lt_union_shaft (v R : ℝ) :
    (head v R ∩ {x | E0.rad (co x) < R}) ∪ shaft v R = head v R ∪ shaft v R := by
  refine Subset.antisymm (union_subset_union_left _ inter_subset_left) ?_
  rintro x (h | h)
  · obtain ⟨h1, h2⟩ := mem_head_iff.1 h
    rcases h2.lt_or_eq with h3 | h3
    · exact Or.inl ⟨h, h3⟩
    · exact Or.inr (mem_shaft_iff.2 ⟨h3, by linarith⟩)
  · exact Or.inr h

/-! ### The interior of a spear -/

/-- In `ℝ × ℂ`, the interior of `K ∩ O`, `K` convex with non-empty interior and `O` open, is dense and
locally connected in `K ∩ O`. -/
theorem isPortly_interior_convex {K O : Set (ℝ × ℂ)} (hK : Convex ℝ K) (hne : (interior K).Nonempty)
    (hO : IsOpen O) : IsPortly (Subtype.val ⁻¹' interior (K ∩ O) : Set ↥(K ∩ O)) := by
  have ho : IsOpen (Subtype.val ⁻¹' interior (K ∩ O) : Set ↥(K ∩ O)) :=
    isOpen_interior.preimage continuous_subtype_val
  rw [← isSkeletal_compl_iff]
  refine isSkeletal_of_local ho.isClosed_compl fun x N hN => ?_
  rw [compl_compl]
  obtain ⟨N', hN', hNN'⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN' (hO.mem_nhds x.2.2))
  have himg : (Subtype.val '' (Subtype.val ⁻¹' Metric.ball x.1 r ∩
      (Subtype.val ⁻¹' interior (K ∩ O) : Set ↥(K ∩ O)))) = Metric.ball x.1 r ∩ interior K := by
    rw [← preimage_inter, Subtype.image_preimage_coe, interior_inter, hO.interior_eq]
    ext y
    constructor
    · rintro ⟨-, h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (hrN h1).2
      exact ⟨⟨interior_subset h2, h3⟩, h1, h2, h3⟩
  refine ⟨Subtype.val ⁻¹' Metric.ball x.1 r, Metric.isOpen_ball.preimage continuous_subtype_val,
    Metric.mem_ball_self hr, fun y hy => hNN' (hrN hy).1, ?_, ?_⟩
  · rw [← image_nonempty (f := (Subtype.val : ↥(K ∩ O) → ℝ × ℂ)), himg]
    have h1 : x.1 ∈ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hne]; exact subset_closure x.2.1
    exact mem_closure_iff.1 h1 _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  · rw [← IsInducing.subtypeVal.isPreconnected_image, himg]
    exact ((convex_ball _ _).inter hK.interior).isPreconnected

/-- The coordinates `(τ − r/2, r e^{iθ})`, in which a spear is `[v, +∞[ × 𝔻̄_R`. -/
noncomputable def shear : Mod0 ≃ₜ ℝ × ℂ := co.trans
  { toFun := fun x => (x.1 - ‖x.2‖ / 2, x.2)
    invFun := fun x => (x.1 + ‖x.2‖ / 2, x.2)
    left_inv := fun x => by simp
    right_inv := fun x => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem isPortly_interior_of_shear {S : Set Mod0} {K O : Set (ℝ × ℂ)} (hS : S = shear ⁻¹' (K ∩ O))
    (hK : Convex ℝ K) (hne : (interior K).Nonempty) (hO : IsOpen O) :
    IsPortly (Subtype.val ⁻¹' interior S : Set S) := by
  have h := isPortly_preimage (shear.subtype (p := (· ∈ S)) (q := (· ∈ K ∩ O))
    fun x => by rw [hS]; exact Iff.rfl) (isPortly_interior_convex hK hne hO)
  convert h using 1
  ext x
  show (x : Mod0) ∈ interior S ↔ shear x ∈ interior (K ∩ O)
  have h1 : interior S = shear ⁻¹' interior (K ∩ O) := by rw [hS, shear.preimage_interior]
  exact Set.ext_iff.1 h1 x

theorem interior_box_nonempty (v : ℝ) {R : ℝ} (hR : 0 < R) :
    (interior (Ici v ×ˢ Metric.closedBall (0 : ℂ) R)).Nonempty := by
  rw [interior_prod_eq, interior_Ici]
  exact ⟨(v + 1, 0), by simp, interior_mono Metric.ball_subset_closedBall
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self hR)⟩

/-- The interior of a spear is dense and locally connected in the spear. -/
theorem isPortly_interior_spear (v : ℝ) {R : ℝ} (hR : 0 < R) :
    IsPortly (Subtype.val ⁻¹' interior (spear v R) : Set (spear v R)) := by
  refine isPortly_interior_of_shear (K := Ici v ×ˢ Metric.closedBall (0 : ℂ) R) (O := univ) ?_
    ((convex_Ici v).prod (convex_closedBall _ _)) (interior_box_nonempty v hR) isOpen_univ
  ext x
  rw [inter_univ]
  show _ ↔ _ ∧ _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Iff.rfl

/-- The interior of a blunt spear is dense and locally connected in the blunt spear. -/
theorem isPortly_interior_bspear (v : ℝ) {R : ℝ} (hR : 0 < R) :
    IsPortly (Subtype.val ⁻¹' interior (bspear v R) : Set (bspear v R)) := by
  refine isPortly_interior_of_shear (K := Ici v ×ˢ Metric.closedBall (0 : ℂ) R) (O := {x | x.2 ≠ 0}) ?_
    ((convex_Ici v).prod (convex_closedBall _ _)) (interior_box_nonempty v hR)
    (isOpen_ne_fun continuous_snd continuous_const)
  ext x
  show (x ∈ spear v R ∧ _) ↔ (_ ∧ _) ∧ _
  rw [mem_reg_iff0, Metric.mem_closedBall, dist_zero_right]
  exact Iff.rfl

end Model

/-! ## 2. Singular isomorphisms between subsets -/

section SingIso

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- **A singular `𝕄`-isomorphism `φ : S → T`** between a subset `S` of `M` and a subset `T` of `N`: a
homeomorphism that is an a.e. `𝕄`-morphism in the words of `BTZ_1.tex:263`, « a continuous map whose
(co)restriction `𝒰 → 𝒱` is an `𝕄`-morphism for some `𝒰 ⊂ reg`, `𝒱 ⊂ reg` dense and locally connected »
in `S` and in `T`. The structure of `S` is that of `M` on the interior of `S`; so `𝒰` and `𝒱` are made of
points interior to `S` and to `T`. It is an a.e. morphism for the structures induced on `S` and `T`
(`isSingIso_iff_induced`), and its inverse is one also (`IsSingIso.symm`). -/
def IsSingIso {S : Set M} {T : Set N} (φ : S ≃ₜ T) : Prop :=
  ∃ (P : Set S) (Q : Set T), IsPortly P ∧ IsPortly Q ∧ MapsTo φ P Q ∧
    (∀ x ∈ P, (x : M) ∈ interior S ∩ Reg 𝐆 𝐗 M) ∧ (∀ y ∈ Q, (y : N) ∈ interior T ∩ Reg 𝐆 𝐗 N) ∧
    ∀ x ∈ P, ∃ c ∈ aeAtlas 𝐆 𝐗 M, ∃ c' ∈ aeAtlas 𝐆 𝐗 N, (x : M) ∈ c.source ∧ (φ x : N) ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c' (φ y) = g • c y

/-- The interior of `S` is dense and locally connected in `S` as soon as `S` has a singular isomorphism. -/
theorem IsSingIso.isPortly_interior {S : Set M} {T : Set N} {φ : S ≃ₜ T} (h : IsSingIso φ) :
    IsPortly (Subtype.val ⁻¹' interior S : Set S) := by
  obtain ⟨P, Q, hP, -, -, h1, -⟩ := h
  exact hP.mono (fun x hx => (h1 x hx).1) (isOpen_interior.preimage continuous_subtype_val)

theorem IsSingIso.symm {S : Set M} {T : Set N} {φ : S ≃ₜ T} (h : IsSingIso φ) : IsSingIso φ.symm := by
  obtain ⟨P, Q, hP, hQ, hm, h1, h2, h3⟩ := h
  refine ⟨φ.symm ⁻¹' P, P, isPortly_preimage φ.symm hP, hP, fun y hy => hy, fun y hy => ?_, h1, fun y hy => ?_⟩
  · have := h2 _ (hm hy)
    rwa [φ.apply_symm_apply] at this
  · obtain ⟨c, hc, c', hc', hx, hx', g, hg⟩ := h3 _ hy
    rw [φ.apply_symm_apply] at hx'
    refine ⟨c', hc', c, hc, hx', hx, g⁻¹, ?_⟩
    filter_upwards [φ.symm.continuous.continuousAt.eventually hg] with z hz
    rw [φ.apply_symm_apply] at hz
    rw [hz, inv_smul_smul]

/-- Two charts of the atlas at a point differ by an isometry. -/
theorem eventually_chart_eq {c c' : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M)
    (hc' : c' ∈ aeAtlas 𝐆 𝐗 M) {x : M} (hx : x ∈ c.source) (hx' : x ∈ c'.source) :
    ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c' y = g • c y :=
  (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1.1.eventually_smul_eq hc hc' hx hx'

/-- **A chart restricts to a singular isomorphism**: `f` an a.e. morphism of an open subset `W` of `N` onto
an open subset of `M`, a homeomorphism on it, and `T ⊆ W` with dense and locally connected interior. -/
theorem isSingIso_restrict [LocallyConnectedSpace N] {W : Opens N} {f : W → M} (hf : IsAEMorphism 𝐆 𝐗 f)
    (ho : IsOpenEmbedding f) {T : Set N} (hT : T ⊆ W)
    (hP : IsPortly (Subtype.val ⁻¹' interior T : Set T)) {S : Set M} (ψ : S ≃ₜ T)
    (hψ : ∀ s : S, f ⟨ψ s, hT (ψ s).2⟩ = s) : IsSingIso ψ := by
  set Q : Set T := {t | (t : N) ∈ interior T ∩ Reg 𝐆 𝐗 N} with hQdef
  have hQ : IsPortly Q := by
    set I : Set T := Subtype.val ⁻¹' interior T with hI
    have hIo : IsOpenEmbedding (fun i : I => (i.1.1 : N)) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      convert (isOpen_interior : IsOpen (interior T)) using 1
      ext y
      exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hy => ⟨⟨⟨y, interior_subset hy⟩, hy⟩, rfl⟩⟩
    haveI : LocallyConnectedSpace I := hIo.locallyConnectedSpace
    have h := ((isPortly_reg 𝐆 𝐗 N).preimage_of_isLocalHomeomorph hIo.isLocalHomeomorph).trans hP
    convert h using 1
    ext t
    exact ⟨fun ht => ⟨⟨t, ht.1⟩, ht.2, rfl⟩, by rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩⟩
  have hch : ∀ s : S, (ψ s : N) ∈ interior T ∩ Reg 𝐆 𝐗 N →
      ∃ c ∈ aeAtlas 𝐆 𝐗 M, ∃ c' ∈ aeAtlas 𝐆 𝐗 N, (s : M) ∈ c.source ∧ (ψ s : N) ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ y in 𝓝 s, c' (ψ y) = g • c y := by
    intro s hs
    set w : W := ⟨ψ s, hT (ψ s).2⟩ with hw
    have hwR : w ∈ Reg 𝐆 𝐗 W := by rw [reg_opensSingular]; exact hs.2
    obtain ⟨c₀, hc₀, c, hc, hx₀, hx, g, hg⟩ := exists_charts hf ho hwR
    obtain ⟨c₁, hc₁, c', hc', hx₁, hx', g', hg'⟩ :=
      exists_charts (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal hwR
    obtain ⟨h, hh⟩ := eventually_chart_eq hc₀ hc₁ hx₀ hx₁
    rw [hψ] at hx
    refine ⟨c, hc, c', hc', hx, hx', g' * h * g⁻¹, ?_⟩
    have hcont : ContinuousAt (fun y : S => (⟨ψ y, hT (ψ y).2⟩ : W)) s :=
      ((continuous_subtype_val.comp ψ.continuous).subtype_mk _).continuousAt
    filter_upwards [hcont.eventually hg, hcont.eventually hg', hcont.eventually hh] with y h1 h2 h3
    rw [hψ] at h1
    rw [h1, mul_smul, mul_smul, inv_smul_smul, ← h3]
    exact h2
  refine ⟨ψ ⁻¹' Q, Q, isPortly_preimage ψ hQ, hQ, fun _ h => h, fun s hs => ⟨?_, ?_⟩, fun _ h => h,
    fun s hs => hch s hs⟩
  · refine mem_interior.2 ⟨f '' (Subtype.val ⁻¹' interior T), ?_,
      ho.isOpenMap _ (isOpen_interior.preimage continuous_subtype_val), ⟨_, hs.1, hψ s⟩⟩
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hψ (ψ.symm ⟨w, interior_subset hw⟩)
    simp only [Homeomorph.apply_symm_apply] at h1
    have h2 : f w = f ⟨w, hT (interior_subset hw)⟩ := rfl
    rw [h2, h1]; exact Subtype.coe_prop _
  · obtain ⟨c, hc, -, -, hx, -⟩ := hch s hs
    exact mem_support.2 ⟨c, hc, hx⟩

/-- **On an open subset `O` of `M` contained in `S`, a singular isomorphism is an a.e. morphism `O → N`.** -/
theorem IsSingIso.isAEMorphism_restrict [LocallyConnectedSpace M] {S : Set M} {T : Set N} {φ : S ≃ₜ T}
    (h : IsSingIso φ) {O : Opens M} (hO : (O : Set M) ⊆ S) :
    IsAEMorphism 𝐆 𝐗 (fun x : O => (φ ⟨x, hO x.2⟩ : N)) := by
  obtain ⟨P, Q, hP, -, hm, h1, h2, h3⟩ := h
  have hi : IsOpenEmbedding (fun x : O => (⟨x, hO x.2⟩ : S)) := by
    refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal, ?_⟩
    convert O.isOpen.preimage (continuous_subtype_val (p := (· ∈ S))) using 1
    ext s
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hs => ⟨⟨s, hs⟩, rfl⟩⟩
  haveI : LocallyConnectedSpace O := O.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hc : Continuous (fun x : O => (φ ⟨x, hO x.2⟩ : N)) :=
    continuous_subtype_val.comp (φ.continuous.comp hi.continuous)
  have hA := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 O).1
  have hB := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N).1
  have hR : ∀ x : O, (⟨x, hO x.2⟩ : S) ∈ P → x ∈ Reg 𝐆 𝐗 O := fun x hx => by
    rw [reg_opensSingular]; exact (h1 _ hx).2
  refine (isAEMorphismOf_iff hB).2 ⟨hc, _, hP.preimage_of_isLocalHomeomorph hi.isLocalHomeomorph,
    IsRegularOn.of_exists hA.1 hB.1 (hP.isOpen.preimage hi.continuous) (fun x hx => hR x hx)
    (fun x hx => (h2 _ (hm hx)).2) hc.continuousOn fun x hx => ?_⟩
  obtain ⟨c, hc, c', hc', hx1, hx2, g, hg⟩ := h3 _ hx
  obtain ⟨c₀, hc₀, c₁, hc₁, hx₀, hx₁, g₁, hg₁⟩ :=
    exists_charts (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal (hR x hx)
  obtain ⟨k, hk⟩ := eventually_chart_eq hc₁ hc hx₁ hx1
  refine ⟨c₀, hc₀, c', hc', hx₀, hx2, g * k * g₁, ?_⟩
  filter_upwards [hi.continuous.continuousAt.eventually hg, hg₁,
    continuous_subtype_val.continuousAt.eventually hk] with y h1 h2 h3
  rw [h1, mul_smul, mul_smul, ← h2, ← h3]

/-! ### The structure induced on a subset -/

/-- **The structure induced on `S ⊆ M`**: the maximal a.e. atlas of `S` for which the inclusion in `M` is an
a.e. morphism; it exists when the interior of `S` is dense and locally connected in `S`
(`inducedAtlas_spec`), and is by convention empty otherwise. -/
noncomputable def inducedAtlas (S : Set M) : Set (OpenPartialHomeomorph S 𝐗) :=
  aePullback 𝐆 (aeAtlas 𝐆 𝐗 M) (Subtype.val : S → M)

/-- `S` is a singular `𝕄`-manifold as soon as its interior is dense and locally connected in `S`. -/
theorem inducedAtlas_spec [LocallyConnectedSpace M] {S : Set M}
    (hP : IsPortly (Subtype.val ⁻¹' interior S : Set S)) :
    IsMaximalAEAtlas 𝐆 (inducedAtlas S) ∧
      IsAEMorphismOf 𝐆 (inducedAtlas S) (aeAtlas 𝐆 𝐗 M) (Subtype.val : S → M) := by
  have hB := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1
  have hid : IsSingIso (Homeomorph.refl S) :=
    isSingIso_restrict (W := ⊤) (isAEMorphism_opensSingular_val ⊤)
      (⊤ : Opens M).isOpen.isOpenEmbedding_subtypeVal (subset_univ S) hP (Homeomorph.refl S) fun _ => rfl
  obtain ⟨P, -, hP', -, -, h1, -⟩ := hid
  refine aePullback_spec_of_isAELocalHomeomorph hB continuous_subtype_val
    ⟨P, Reg 𝐆 𝐗 M, hP', isPortly_reg 𝐆 𝐗 M, subset_rfl, fun x hx => (h1 x hx).2, ?_⟩
  refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
  have hi : IsOpenEmbedding (fun y : interior S => (⟨y, interior_subset y.2⟩ : S)) := by
    refine ⟨IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal, ?_⟩
    convert isOpen_interior.preimage (continuous_subtype_val (p := (· ∈ S))) using 1
    ext s
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hs => ⟨⟨s, hs⟩, rfl⟩⟩
  have ho : IsOpenEmbedding (Subtype.val : interior S → M) := isOpen_interior.isOpenEmbedding_subtypeVal
  have hxI : (x : M) ∈ interior S := (h1 x hx).1
  haveI : Nonempty (interior S) := ⟨⟨x, hxI⟩⟩
  refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans (ho.toOpenPartialHomeomorph _), ?_, ?_⟩
  · have : x ∈ range (fun y : interior S => (⟨y, interior_subset y.2⟩ : S)) := ⟨⟨x, hxI⟩, rfl⟩
    simpa using this
  · intro y hy
    have hy' : y ∈ range (fun y : interior S => (⟨y, interior_subset y.2⟩ : S)) := by simpa using hy
    obtain ⟨z, rfl⟩ := hy'
    have : (hi.toOpenPartialHomeomorph _).symm (⟨z, interior_subset z.2⟩ : S) = z :=
      hi.toOpenPartialHomeomorph_left_inv
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, this]; rfl

/-- The converse: if there is a structure on `S`, it is the induced one. -/
theorem inducedAtlas_spec_of_nonempty {S : Set M} (h : (inducedAtlas S).Nonempty) :
    IsMaximalAEAtlas 𝐆 (inducedAtlas S) ∧
      IsAEMorphismOf 𝐆 (inducedAtlas S) (aeAtlas 𝐆 𝐗 M) (Subtype.val : S → M) := by
  refine aePullback_spec ?_
  by_contra h'
  rw [inducedAtlas, aePullback, dif_neg h'] at h
  exact h.ne_empty rfl

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- A point of `S` at which the inclusion is a local homeomorphism is interior to `S`. -/
theorem mem_interior_of_isLocalHomeomorphOn {S : Set M} {P : Set S}
    (h : IsLocalHomeomorphOn (Subtype.val : S → M) P) {x : S} (hx : x ∈ P) : (x : M) ∈ interior S := by
  obtain ⟨e, hxe, he⟩ := h x hx
  rw [mem_interior_iff_mem_nhds, ← (h.map_nhds_eq hx)]
  exact mem_map.2 (univ_mem' fun y => y.2)

/-- **A singular isomorphism is an a.e. morphism for the induced structures**, that is an isomorphism of
singular `𝕄`-manifolds. -/
theorem isSingIso_iff_induced [LocallyConnectedSpace M] [LocallyConnectedSpace N] {S : Set M} {T : Set N}
    (hS : S.Nonempty) (φ : S ≃ₜ T) :
    IsSingIso φ ↔ IsAEMorphismOf 𝐆 (inducedAtlas S) (inducedAtlas T) φ := by
  constructor
  · intro h
    obtain ⟨hA, hAv⟩ := inducedAtlas_spec h.isPortly_interior
    obtain ⟨hB, hBv⟩ := inducedAtlas_spec h.symm.isPortly_interior
    obtain ⟨P, Q, hP, -, hm, h1, h2, h3⟩ := h
    have hP1 := hAv.isPortly_regLocusOf
    have hQ1 := hBv.isPortly_regLocusOf
    have r1 := isRegularOn_regLocusOf (G := 𝐆) (inducedAtlas S) (aeAtlas 𝐆 𝐗 M) (Subtype.val : S → M)
    have r2 := isRegularOn_regLocusOf (G := 𝐆) (inducedAtlas T) (aeAtlas 𝐆 𝐗 N) (Subtype.val : T → N)
    have hU := (hP.inter hP1).inter (isPortly_preimage φ hQ1)
    refine (isAEMorphismOf_iff hB.1).2 ⟨φ.continuous, _, hU, IsRegularOn.of_exists hA.1.1 hB.1.1 hU.isOpen
      (fun x hx => r1.subset_support hx.1.2) (fun x hx => r2.subset_support hx.2) φ.continuous.continuousOn
      fun x hx => ?_⟩
    obtain ⟨c, hc, c', hc', hx1, hx2, g, hg⟩ := h3 x hx.1.1
    obtain ⟨a, ha, hxa⟩ := mem_support.1 (r1.subset_support hx.1.2)
    obtain ⟨b, hb, hxb⟩ := mem_support.1 (r2.subset_support hx.2)
    obtain ⟨g₁, hg₁⟩ := r1.exists_smul_eq x hx.1.2 a ha c hc hxa hx1
    obtain ⟨g₂, hg₂⟩ := r2.exists_smul_eq (φ x) hx.2 b hb c' hc' hxb hx2
    refine ⟨a, ha, b, hb, hxa, hxb, g₂⁻¹ * g * g₁, ?_⟩
    filter_upwards [hg, hg₁, φ.continuous.continuousAt.eventually hg₂] with y k1 k2 k3
    rw [mul_smul, mul_smul, ← k2, ← k1, k3, inv_smul_smul]
  · intro hf
    haveI : Nonempty S := hS.to_subtype
    haveI : Nonempty T := φ.symm.surjective.nonempty
    obtain ⟨U, V, hU, hV, hVB, hUV, hr⟩ := hf.exists_isRegularOn
    have hneA : (inducedAtlas S).Nonempty := by
      obtain ⟨x, hx⟩ := hU.dense.nonempty
      obtain ⟨a, ha, -⟩ := mem_support.1 (hr.subset_support hx); exact ⟨a, ha⟩
    have hneB : (inducedAtlas T).Nonempty := by
      obtain ⟨x, hx⟩ := hV.dense.nonempty
      obtain ⟨a, ha, -⟩ := mem_support.1 (hVB hx); exact ⟨a, ha⟩
    obtain ⟨-, hAv⟩ := inducedAtlas_spec_of_nonempty hneA
    obtain ⟨-, hBv⟩ := inducedAtlas_spec_of_nonempty hneB
    have hP1 := hAv.isPortly_regLocusOf
    have hQ1 := hBv.isPortly_regLocusOf
    have r1 := isRegularOn_regLocusOf (G := 𝐆) (inducedAtlas S) (aeAtlas 𝐆 𝐗 M) (Subtype.val : S → M)
    have r2 := isRegularOn_regLocusOf (G := 𝐆) (inducedAtlas T) (aeAtlas 𝐆 𝐗 N) (Subtype.val : T → N)
    have hW := (hU.inter hP1).inter (isPortly_preimage φ hQ1)
    refine ⟨_, _, hW, hQ1, fun x hx => hx.2, fun x hx => ⟨?_, r1.mapsTo hx.1.2⟩,
      fun y hy => ⟨?_, r2.mapsTo hy⟩, fun x hx => ?_⟩
    · exact mem_interior_of_isLocalHomeomorphOn r1.isLocalHomeomorphOn hx.1.2
    · exact mem_interior_of_isLocalHomeomorphOn r2.isLocalHomeomorphOn hy
    · obtain ⟨a, ha, hxa⟩ := mem_support.1 (hr.subset_support hx.1.1)
      obtain ⟨b, hb, hxb⟩ := mem_support.1 (r2.subset_support hx.2)
      obtain ⟨c, hc, hxc⟩ := mem_support.1 (r1.mapsTo hx.1.2)
      obtain ⟨c', hc', hxc'⟩ := mem_support.1 (r2.mapsTo hx.2)
      obtain ⟨g, hg⟩ := hr.exists_smul_eq x hx.1.1 a ha b hb hxa hxb
      obtain ⟨g₁, hg₁⟩ := r1.exists_smul_eq x hx.1.2 a ha c hc hxa hxc
      obtain ⟨g₂, hg₂⟩ := r2.exists_smul_eq (φ x) hx.2 b hb c' hc' hxb hxc'
      refine ⟨c, hc, c', hc', hxc, hxc', g₂ * g * g₁⁻¹, ?_⟩
      filter_upwards [hg, hg₁, φ.continuous.continuousAt.eventually hg₂] with y k1 k2 k3
      rw [k3, k1, k2, mul_smul, mul_smul, inv_smul_smul]

end SingIso

/-! ## 3. The definitions -/

section Defs

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

/-- **A BTZ line**: a singular line, that is a connected component of `sing(M)` (`BTZ_1.tex:273`), through a
point of type `0`. All its points are of type `0` (`IsBTZLine.subset`). -/
def IsBTZLine (Δ : Set M) : Prop := ∃ q ∈ singType M 0, Δ = connectedComponentIn (Sing 𝐆 𝐗 M) q

/-- **The open ray `]p, +∞[`** of the BTZ line `Δ`: the points of `Δ` in the causal future of `p`, `p` left out. -/
def openRay (C : Causal.Causality M) (Δ : Set M) (p : M) : Set M := {q ∈ Δ | C.le ⊤ p q ∧ q ≠ p}

/-- `φ⁻¹(A)`, as a subset of `M`, for `φ` defined on `U ⊆ M`. -/
def pull {U : Set M} {T : Set Mod0} (φ : U ≃ₜ T) (A : Set Mod0) : Set M := {q | ∃ h : q ∈ U, (φ ⟨q, h⟩ : Mod0) ∈ A}

/-- `btzdef:spear_neighborhood` (`BTZ_1.tex:611–620`). **`U` is a spear neighbourhood around `Δ`, of vertex `p ∈ Δ` and
radius `R > 0`**: a neighbourhood of `]p, +∞[` for which there is a singular `𝕄`-isomorphism
`φ : U → J⁺(φ(p)) ∩ {r ≤ R} ⊆ 𝔼₀` with `φ(p) = (v, 0, 0)`, and the boundary of `U` is the union of the head
`φ⁻¹{r = 2(τ − v), r ≤ R}` and of the shaft `φ⁻¹{r = R, τ ≥ v + R/2}`. The number `v` can be prescribed
(`isSpearNbhd_iff_vertex`): with `v = −2R` the vertex is the printed one. -/
structure IsSpearNbhd (C : Causal.Causality M) (Δ : Set M) (p : M) (R : ℝ) (U : Set M) : Prop where
  isBTZLine : IsBTZLine Δ
  mem : p ∈ Δ
  pos : 0 < R
  mem_nhdsSet : U ∈ 𝓝ˢ (openRay C Δ p)
  iso : ∃ (v : ℝ) (φ : U ≃ₜ spear v R), IsSingIso φ ∧ (∃ h : p ∈ U, (φ ⟨p, h⟩ : Mod0) = vertex v) ∧
    frontier U = pull φ (head v R ∪ shaft v R)

/-- `btzdef:blunt_spear_neighborhood` (`BTZ_1.tex:621–629`). **`U` is a blunt spear neighbourhood of radius `R > 0`** in the
`𝔼_{>0}`-manifold `M*`: its interior is dense and locally connected in `U`, and there is a singular `𝕄`-isomorphism
`φ : U* → V* = reg(J⁺((v, 0, 0)) ∩ {r ≤ R}) ⊆ reg(𝔼₀)`, for some point `(v, 0, 0)` of `sing(𝔼₀)`; `U*` is `reg_{>0}(U)`, the star
of l.596, and it is `U` (`inter_regType_eq`). The head and the shaft of `V*` are `bhead v R` and `bshaft v R`. -/
structure IsBluntSpearNbhd (R : ℝ) (U : Set M) : Prop where
  pos : 0 < R
  isPortly : IsPortly (Subtype.val ⁻¹' interior U : Set U)
  iso : ∃ (v : ℝ) (φ : (U ∩ regType M {β | 0 < β} : Set M) ≃ₜ bspear v R), IsSingIso φ

theorem IsBTZLine.subset (hM : IsEGeZeroManifold M) {Δ : Set M} (h : IsBTZLine Δ) : Δ ⊆ singType M 0 := by
  obtain ⟨q, hq, rfl⟩ := h
  rw [connectedComponentIn_sing hM hq]
  exact connectedComponentIn_subset _ _

theorem IsBTZLine.eq_of_mem {Δ : Set M} (h : IsBTZLine Δ) {p : M} (hp : p ∈ Δ) :
    Δ = connectedComponentIn (Sing 𝐆 𝐗 M) p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact connectedComponentIn_eq hp

/-- In an `𝔼_{>0}`-manifold there is no BTZ point: `U* = U`. -/
theorem inter_regType_eq (hM : BTZType.IsEManifold M {β | 0 < β}) (U : Set M) : U ∩ regType M {β | 0 < β} = U := by
  have hM' : IsEGeZeroManifold M := fun x hx => by
    obtain ⟨α, h0, h⟩ := hM x hx; exact ⟨α, show (0 : ℝ) ≤ α from le_of_lt h0, h⟩
  refine inter_eq_left.2 fun x _ => ?_
  haveI := hM'.locallyConnectedSpace
  rw [regType_pos_eq hM']
  intro hx
  obtain ⟨α, h0, h⟩ := hM x hx.1
  exact (ne_of_gt h0) (h.unique hx.1 hx.2)

/-- **Of the clause « whose interior is dense and locally connected in `U` » nothing is lost if it is left out**: it follows from
the isomorphism. -/
theorem isBluntSpearNbhd_iff (hM : BTZType.IsEManifold M {β | 0 < β}) {R : ℝ} {U : Set M} :
    IsBluntSpearNbhd R U ↔ 0 < R ∧ ∃ (v : ℝ) (φ : U ≃ₜ bspear v R), IsSingIso φ := by
  have h := inter_regType_eq hM U
  constructor
  · rintro ⟨h1, -, h2⟩
    rw [h] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨v, φ, hφ⟩ := h2
    refine ⟨h1, hφ.isPortly_interior, ?_⟩
    rw [h]; exact ⟨v, φ, hφ⟩

end Defs

/-! ## 4. Charts into `𝔼₀`, along the axis and for the causal relation -/

section Charts

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

theorem none_ne_twoPi : (none : AIdx) ≠ twoPi := by simp [twoPi]

/-- **Along the axis, the change of chart is a translation**: on an interval `I` of the axis of a chart `e` into `𝔼₀`,
that a second chart `e'` covers, `e'` is `(t, 0) ↦ (t + c, 0)` with one constant `c`. -/
theorem axis_translation {a : AIdx} {e e' : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) (he' : IsEChart a e')
    {I : Set ℝ} (hI : IsPreconnected I) (h1 : ∀ t ∈ I, ((t, 0) : ℝ × ℂ) ∈ e.target)
    (h2 : ∀ t ∈ I, e.symm (t, 0) ∈ e'.source) : ∃ c : ℝ, ∀ t ∈ I, e' (e.symm (t, 0)) = (t + c, 0) := by
  have hS : ∀ t ∈ I, e.symm (t, 0) ∈ Sing 𝐆 𝐗 M := fun t ht =>
    (he.mem_sing_iff none_ne_twoPi (e.map_target (h1 t ht))).2 (by rw [e.right_inv (h1 t ht)])
  have hloc : ∀ t ∈ I, a = none ∧ ∃ t₀ : ℝ, ∀ᶠ s in 𝓝[I] t, (e' (e.symm (s, 0))).1 - s = t₀ := by
    intro t ht
    obtain ⟨hab, t₀, h⟩ := slice_transition he he' (hS t ht) (e.map_target (h1 t ht)) (h2 t ht)
    refine ⟨hab.symm, t₀, ?_⟩
    have hc : ContinuousAt (fun s : ℝ => e.symm ((s, 0) : ℝ × ℂ)) t :=
      ContinuousAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℂ)) (e.continuousAt_symm (h1 t ht))
        (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [nhdsWithin_le_nhds (hc.eventually h), self_mem_nhdsWithin] with s hs hsI
    rw [hs, e.right_inv (h1 s hsI)]; ring
  rcases I.eq_empty_or_nonempty with rfl | ⟨t₁, ht₁⟩
  · exact ⟨0, fun t ht => ht.elim⟩
  have hconst : ∀ t ∈ I, (e' (e.symm (t, 0))).1 - t = (e' (e.symm (t₁, 0))).1 - t₁ := by
    haveI : PreconnectedSpace I := Subtype.preconnectedSpace hI
    have hl : IsLocallyConstant (fun t : I => (e' (e.symm ((t : ℝ), 0))).1 - t) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      obtain ⟨-, t₀, h⟩ := hloc t t.2
      have h' : ∀ᶠ s : I in 𝓝 t, (e' (e.symm ((s : ℝ), 0))).1 - s = t₀ := by
        rw [nhds_subtype_eq_comap_nhdsWithin]; exact h.comap _
      filter_upwards [h'] with s hs
      rw [hs, h'.self_of_nhds]
    exact fun t ht => hl.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₁, ht₁⟩
  refine ⟨(e' (e.symm (t₁, 0))).1 - t₁, fun t ht => Prod.ext ?_ ?_⟩
  · have := hconst t ht
    show (e' (e.symm (t, 0))).1 = t + _
    linarith
  · obtain ⟨rfl, -⟩ := hloc t ht
    exact (he'.mem_sing_iff none_ne_twoPi (h2 t ht)).1 (hS t ht)

/-- **The BTZ line of a chart that has a whole half-axis does not converge in `M`.** -/
theorem axis_noLimit (hM : IsEGeZeroManifold M) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {a : ℝ}
    (h : ∀ t, a ≤ t → ((t, 0) : ℝ × ℂ) ∈ e.target) (q : M) : ¬ Tendsto (fun t : ℝ => e.symm (t, 0)) atTop (𝓝 q) := by
  intro hq
  obtain ⟨e', ⟨b, he'⟩, hqe⟩ := hM.exists_chart q
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hq.eventually (e'.open_source.mem_nhds hqe))
  obtain ⟨c, hc⟩ := axis_translation he he' (I := Ici (max a T)) isPreconnected_Ici
    (fun t ht => h t ((le_max_left _ _).trans ht)) fun t ht => hT t ((le_max_right _ _).trans ht)
  have h1 : Tendsto (fun t : ℝ => (e' (e.symm (t, 0))).1) atTop (𝓝 (e' q).1) :=
    (continuous_fst.tendsto _).comp ((e'.continuousAt hqe).tendsto.comp hq)
  have h2 : Tendsto (fun t : ℝ => (e' (e.symm (t, 0))).1) atTop atTop := by
    refine (tendsto_atTop_add_const_right atTop c tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (max a T)] with t ht
    rw [hc t ht]; rfl
  exact not_tendsto_nhds_of_tendsto_atTop h2 _ h1

/-- A chart into `𝔼_a` in the printed coordinates is a chart into the model of lean-causal. -/
theorem exists_isAEChart {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) (hne : e.source.Nonempty) :
    ∃ e₁ : OpenPartialHomeomorph M (Causal.MassAModel a), Causal.IsAEChart 𝐆 𝐗 e₁ ∧ e₁.source = e.source ∧
      ∀ y ∈ e.source, e₁ y = modelIso a ((eCoord a).symm (e y)) := by
  set S : Opens M := ⟨e.source, e.open_source⟩
  haveI : Nonempty S := hne.to_subtype
  set f : S → EAll a := fun y => (eCoord a).symm (e y) with hf
  have ho : IsOpenEmbedding f := by
    refine (eCoord a).symm.isOpenEmbedding.comp ?_
    exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  have h1 := isAEChart_of_isOpenEmbedding he ho (e := ho.toOpenPartialHomeomorph f) rfl
  have h2 := isAEChart_of_isOpenEmbedding (isAEMorphism_opensSingular_val S) S.isOpen.isOpenEmbedding_subtypeVal
    (e := S.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) rfl
  refine ⟨_, (h2.symm.trans h1).trans (isAEChart_modelIso a), by simp [S], fun y hy => ?_⟩
  have h3 : (S.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : S → M)).symm y = ⟨y, hy⟩ :=
    S.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := ⟨y, hy⟩)
  exact congrArg (fun z => modelIso a (f z)) h3

/-- **A chart into `𝔼₀` carries the causal relation**: `x ≤ y` in an open set of `𝔼₀` covered by the chart gives `x ≤ y` in `M`. -/
theorem le_of_chart (h : IsSpacetime C) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {O : Opens E0}
    (hO : (O : Set E0) ⊆ e.target) {x y : E0} (hx : x ∈ O) (hy : y ∈ O) (hxy : E0.causality.le O x y) :
    C.le ⊤ (e.symm x) (e.symm y) := by
  obtain ⟨e₁, he₁, hs, h1⟩ := exists_isAEChart he ⟨_, e.map_target (hO hx)⟩
  obtain ⟨C', hC', huniq, -⟩ := Causal.EModelsBPrime.massA_singular_all (isEManifold_nonneg_iff.1 h.isEManifold)
  obtain rfl := huniq C h.absolutelyMinimal (isNatural_iff.1 h.isNatural)
  have h2 := hC'.2.1 none e₁ he₁
  let U : Opens M := ⟨e.symm '' O, e.symm.isOpen_image_of_subset_source O.isOpen hO⟩
  have hU : ∀ z ∈ O, e.symm z ∈ U := fun z hz => ⟨z, hz, rfl⟩
  have hUs : U ≤ Causal.chartSource e₁ := by
    rintro _ ⟨z, hz, rfl⟩
    show _ ∈ e₁.source
    rw [hs]; exact e.map_target (hO hz)
  have h3 : ∀ z ∈ O, e₁ (e.symm z) = z := fun z hz => by
    rw [h1 _ (e.map_target (hO hz)), e.right_inv (hO hz)]
    exact co.apply_symm_apply z
  have himg : Causal.chartImage e₁ U = O := by
    apply SetLike.coe_injective
    rw [Causal.coe_chartImage_of_le hUs]
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rw [h3 w hw]; exact hw
    · exact fun hz => ⟨_, hU z hz, h3 z hz⟩
  have h4 := (h2 U hUs _ (hU x hx) _ (hU y hy)).1
  rw [himg, h3 x hx, h3 y hy] at h4
  exact C.le_mono le_top (h4.2 hxy)

/-- Along the axis of a chart into `𝔼₀`, `t ≤ t'` gives `≤` in `M`. -/
theorem le_of_axis (h : IsSpacetime C) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {a b : ℝ}
    (hab : a ≤ b) (hI : ∀ s ∈ Icc a b, ((s, 0) : ℝ × ℂ) ∈ e.target) : C.le ⊤ (e.symm (a, 0)) (e.symm (b, 0)) := by
  refine le_of_chart h he (O := ⟨e.target, e.open_target⟩) subset_rfl (hI a (left_mem_Icc.2 hab)) (hI b (right_mem_Icc.2 hab))
    (E0Spear.le_vertical hab fun s hs => hI _ ⟨?_, ?_⟩)
  · nlinarith [hs.1, hs.2]
  · nlinarith [hs.1, hs.2]

end Charts

/-! ## 5. What a spear neighbourhood is: interior, boundary, ray -/

section Spear

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {Δ : Set M} {p : M} {v R : ℝ} {U : Set M}

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem pull_subset {T : Set Mod0} (φ : U ≃ₜ T) (A : Set Mod0) : pull φ A ⊆ U := fun _ h => h.1

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- The point of `U` with image `x`. -/
theorem symm_mem_pull {T : Set Mod0} (φ : U ≃ₜ T) {A : Set Mod0} {x : T} (hx : (x : Mod0) ∈ A) :
    (φ.symm x : M) ∈ pull φ A := ⟨(φ.symm x).2, by simpa using hx⟩

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- **« The boundary of `U` is the union of the head and of the shaft » (l.617) says that `U` is closed and that its interior is
the inverse image of the interior of the spear.** -/
theorem frontier_eq_iff (hR : 0 < R) (φ : U ≃ₜ spear v R) : frontier U = pull φ (head v R ∪ shaft v R) ↔
    IsClosed U ∧ interior U = pull φ (interior (spear v R)) := by
  have h1 : U \ pull φ (head v R ∪ shaft v R) = pull φ (interior (spear v R)) := by
    ext q
    rw [← spear_sdiff hR]
    constructor
    · rintro ⟨hq, h⟩; exact ⟨hq, (φ ⟨q, hq⟩).2, fun h' => h ⟨hq, h'⟩⟩
    · rintro ⟨hq, -, h⟩; exact ⟨hq, fun ⟨_, h'⟩ => h h'⟩
  constructor
  · intro h
    have hcl : IsClosed U := by
      refine isClosed_of_closure_subset ?_
      rw [closure_eq_interior_union_frontier, h]
      exact union_subset interior_subset (pull_subset _ _)
    refine ⟨hcl, ?_⟩
    rw [← h1, ← h, frontier, hcl.closure_eq, sdiff_sdiff_right_self]
    exact (inter_eq_right.2 interior_subset).symm
  · rintro ⟨hcl, h⟩
    rw [frontier, hcl.closure_eq, h, ← h1, sdiff_sdiff_right_self]
    exact inter_eq_right.2 (pull_subset _ _)

/-- **The interior of `U` is the source of a chart into `𝔼₀`**, `φ` read in the coordinates `(τ, r e^{iθ})`. -/
theorem exists_chart [LocallyConnectedSpace M] (hR : 0 < R) {φ : U ≃ₜ spear v R} (hφ : IsSingIso φ)
    (hint : interior U = pull φ (interior (spear v R))) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ e.source = interior U ∧
      e.target = {x | co.symm x ∈ interior (spear v R)} ∧
      (∀ (q : M) (h : q ∈ U), q ∈ interior U → e q = co (φ ⟨q, h⟩)) ∧
      ∀ x : spear v R, (x : Mod0) ∈ interior (spear v R) → e.symm (co x) = φ.symm x := by
  set O : Opens M := ⟨interior U, isOpen_interior⟩ with hOdef
  set f : O → Mod0 := fun x => (φ ⟨x, interior_subset x.2⟩ : Mod0) with hf
  have hfm : IsAEMorphism 𝐆 𝐗 f := hφ.isAEMorphism_restrict (O := O) interior_subset
  have hrange : range f = interior (spear v R) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      have hq : (q : M) ∈ pull φ (interior (spear v R)) := hint ▸ q.2
      exact hq.2
    · intro hx
      have h1 := symm_mem_pull φ (x := ⟨x, interior_subset hx⟩) hx
      rw [← hint] at h1
      exact ⟨⟨_, h1⟩, by simp [hf]⟩
  have ho : IsOpenEmbedding f := by
    refine ⟨(IsEmbedding.subtypeVal.comp φ.isEmbedding).comp (IsEmbedding.inclusion interior_subset), ?_⟩
    rw [hrange]; exact isOpen_interior
  have hne : vertex (v + 1) ∈ interior (spear v R) := (vertex_mem_interior hR).2 (by linarith)
  have h1 := symm_mem_pull φ (x := ⟨_, interior_subset hne⟩) hne
  rw [← hint] at h1
  obtain ⟨e, he, hs, h2⟩ := exists_isEChart (a := none) ho hfm (x := _) (show _ ∈ O from h1)
  have h3 : ∀ (q : M) (h : q ∈ U), q ∈ interior U → e q = co (φ ⟨q, h⟩) := fun q h hq => h2 ⟨q, hq⟩
  have h4 : ∀ x : spear v R, (x : Mod0) ∈ interior (spear v R) → (φ.symm x : M) ∈ interior U ∧
      e (φ.symm x) = co x := fun x hx => by
    have h5 := symm_mem_pull φ hx
    rw [← hint] at h5
    exact ⟨h5, by rw [h3 _ (φ.symm x).2 h5]; simp⟩
  refine ⟨e, he, hs, ?_, h3, fun x hx => ?_⟩
  · ext x
    constructor
    · intro hx
      have h5 := e.map_target hx
      rw [hs] at h5
      have h6 : (e.symm x) ∈ pull φ (interior (spear v R)) := by rw [← hint]; exact h5
      have h7 := h3 _ h6.1 h5
      rw [e.right_inv hx] at h7
      show co.symm x ∈ interior (spear v R)
      rw [h7, co.symm_apply_apply]; exact h6.2
    · intro hx
      obtain ⟨h5, h6⟩ := h4 ⟨co.symm x, interior_subset hx⟩ hx
      rw [co.apply_symm_apply] at h6
      rw [← h6]; exact e.map_source (by rw [hs]; exact h5)
  · obtain ⟨h5, h6⟩ := h4 x hx
    rw [← h6, e.left_inv (by rw [hs]; exact h5)]

/-- The points `φ⁻¹(t, 0, 0)`, `t ≥ v`, are in the future of the vertex and on its singular line. -/
theorem ray_mem (hM : IsSpacetime C) (hR : 0 < R) {φ : U ≃ₜ spear v R} (hφ : IsSingIso φ)
    (hint : interior U = pull φ (interior (spear v R))) (hpU : p ∈ U) (hp : (φ ⟨p, hpU⟩ : Mod0) = vertex v)
    (hp0 : p ∈ singType M 0) {t : ℝ} (ht : v ≤ t) :
    (φ.symm ⟨vertex t, vertex_mem_spear hR.le ht⟩ : M) ∈ connectedComponentIn (Sing 𝐆 𝐗 M) p ∧
      C.le ⊤ p (φ.symm ⟨vertex t, vertex_mem_spear hR.le ht⟩) := by
  haveI := hM.isEManifold.locallyConnectedSpace
  obtain ⟨e, he, hs, htar, h3, h4⟩ := exists_chart hR hφ hint
  -- the ray, as a continuous curve
  set a : Ici v → M := fun t => φ.symm ⟨vertex t, vertex_mem_spear hR.le t.2⟩ with ha
  have hac : Continuous a := continuous_subtype_val.comp (φ.symm.continuous.comp
    ((co.symm.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _))
  have hav : a ⟨v, self_mem_Ici⟩ = p := by
    have : φ.symm ⟨vertex v, vertex_mem_spear hR.le le_rfl⟩ = ⟨p, hpU⟩ := by
      rw [Homeomorph.symm_apply_eq]; exact Subtype.ext hp.symm
    exact congrArg Subtype.val this
  have hmemt : ∀ t : ℝ, v < t → ((t, 0) : ℝ × ℂ) ∈ e.target := fun t ht => by
    rw [htar]; exact (vertex_mem_interior hR).2 ht
  have hae : ∀ t : Ici v, v < t → a t = e.symm ((t : ℝ), 0) := fun t ht => by
    have := h4 ⟨vertex t, vertex_mem_spear hR.le t.2⟩ ((vertex_mem_interior hR).2 ht)
    rw [co_vertex] at this
    exact this.symm
  have haS : ∀ t : Ici v, a t ∈ Sing 𝐆 𝐗 M := fun t => by
    rcases eq_or_lt_of_le (show v ≤ (t : ℝ) from t.2) with h | h
    · have : t = ⟨v, self_mem_Ici⟩ := Subtype.ext h.symm
      rw [this, hav]; exact hp0.1
    · rw [hae t h]
      exact (he.mem_sing_iff none_ne_twoPi (e.map_target (hmemt t h))).2 (by rw [e.right_inv (hmemt t h)])
  refine ⟨?_, ?_⟩
  · haveI : PreconnectedSpace (Ici v) := Subtype.preconnectedSpace isPreconnected_Ici
    exact (isPreconnected_range hac).subset_connectedComponentIn ⟨_, hav⟩
      (by rintro _ ⟨t, rfl⟩; exact haS t) ⟨⟨t, ht⟩, rfl⟩
  · -- a chart at `p`, in which the ray is a translate of the ray of `𝔼₀`
    show C.le ⊤ p (a ⟨t, ht⟩)
    obtain ⟨e', ⟨b, he'⟩, hpe⟩ := IsEGeZeroManifold.exists_chart hM.isEManifold p
    have hb : b = none := by
      have h5 := (hasType_of_isEChart he' hpe).unique hp0.1 hp0.2
      rcases b with _ | θ
      · rfl
      · exact absurd h5 (ne_of_gt θ.2)
    subst hb
    have hnear : ∀ᶠ s : Ici v in 𝓝 ⟨v, self_mem_Ici⟩, a s ∈ e'.source :=
      hac.continuousAt.eventually (by rw [hav]; exact e'.open_source.mem_nhds hpe)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have hsrc : ∀ s : Ici v, (s : ℝ) < v + ε → a s ∈ e'.source := fun s hs => hball (by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [show v ≤ (s : ℝ) from s.2])]
      show (s : ℝ) - v < ε; linarith)
    obtain ⟨c, hc⟩ := axis_translation he he' (I := Ioo v (v + ε)) isPreconnected_Ioo (fun s hs => hmemt s hs.1)
      fun s hs => by rw [← hae ⟨s, hs.1.le⟩ hs.1]; exact hsrc _ hs.2
    have hc' : ∀ s : Ici v, v < s → (s : ℝ) < v + ε → e' (a s) = ((s : ℝ) + c, 0) := fun s h5 h6 => by
      rw [hae s h5]; exact hc s ⟨h5, h6⟩
    have hcp : e' p = (v + c, 0) := by
      have h5 : ContinuousAt (fun s : Ici v => e' (a s)) ⟨v, self_mem_Ici⟩ :=
        ContinuousAt.comp (by rw [hav]; exact e'.continuousAt hpe) hac.continuousAt
      have h6 : Tendsto (fun s : Ici v => e' (a s)) (𝓝[>] ⟨v, self_mem_Ici⟩) (𝓝 (v + c, 0)) := by
        have h7 : Continuous (fun s : Ici v => (((s : ℝ) + c, 0) : ℝ × ℂ)) := by fun_prop
        refine ((h7.tendsto ⟨v, self_mem_Ici⟩).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)] with s h8 h9
        refine (hc' s h8 ?_).symm
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at h9
        linarith [(abs_lt.1 h9).2]
      have h7 := h5.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ⟨v, self_mem_Ici⟩))
      rw [hav] at h7
      exact tendsto_nhds_unique h7 h6
    -- up to `v + ε`, in the chart at `p`
    have hfirst : ∀ s : Ici v, v < s → (s : ℝ) < v + ε → C.le ⊤ p (a s) := fun s h5 h6 => by
      have h7 := le_of_axis hM he' (a := v + c) (b := s + c) (by linarith) fun x hx => by
        rcases eq_or_lt_of_le hx.1 with h8 | h8
        · rw [← h8, ← hcp]; exact e'.map_source hpe
        · have h9 := hc' ⟨x - c, by show v ≤ _; linarith⟩ (by show v < x - c; linarith) (by show x - c < _; linarith [hx.2])
          rw [show ((x, 0) : ℝ × ℂ) = (x - c + c, 0) by rw [sub_add_cancel], ← h9]
          exact e'.map_source (hsrc _ (by show x - c < _; linarith [hx.2]))
      rwa [← hcp, ← hc' s h5 h6, e'.left_inv hpe, e'.left_inv (hsrc s h6)] at h7
    rcases eq_or_lt_of_le ht with h5 | h5
    · have : (⟨t, ht⟩ : Ici v) = ⟨v, self_mem_Ici⟩ := Subtype.ext h5.symm
      rw [this, hav]; exact C.le_refl trivial
    · set s : ℝ := min t (v + ε / 2) with hsdef
      have hs1 : v < s := lt_min h5 (by linarith)
      have hs2 : s < v + ε := (min_le_right _ _).trans_lt (by linarith)
      refine C.le_trans (hfirst ⟨s, hs1.le⟩ hs1 hs2) ?_
      rw [hae ⟨s, hs1.le⟩ hs1, hae ⟨t, ht⟩ h5]
      exact le_of_axis hM he (min_le_left _ _) fun x hx => hmemt x (hs1.trans_le hx.1)

/-- **`]p, +∞[` is `φ⁻¹{(t, 0, 0) : t > v}`** for the `φ` of a spear neighbourhood. -/
theorem openRay_eq (hM : IsSpacetime C) (hΔ : IsBTZLine Δ) (hpΔ : p ∈ Δ) (hR : 0 < R)
    (hn : U ∈ 𝓝ˢ (openRay C Δ p)) {φ : U ≃ₜ spear v R} (hφ : IsSingIso φ)
    (hint : interior U = pull φ (interior (spear v R))) (hpU : p ∈ U) (hp : (φ ⟨p, hpU⟩ : Mod0) = vertex v) :
    openRay C Δ p = pull φ (vertex '' Ioi v) := by
  haveI := hM.isEManifold.locallyConnectedSpace
  have hp0 := hΔ.subset hM.isEManifold hpΔ
  ext q
  constructor
  · intro hq
    have hqi : q ∈ interior U := subset_interior_iff_mem_nhdsSet.2 hn hq
    obtain ⟨e, he, hs, -, h3, -⟩ := exists_chart hR hφ hint
    have hqU : q ∈ U := interior_subset hqi
    have h5 := (he.mem_sing_iff none_ne_twoPi (by rw [hs]; exact hqi)).1 (hΔ.subset hM.isEManifold hq.1).1
    rw [h3 q hqU hqi] at h5
    have h6 : (φ ⟨q, hqU⟩ : Mod0) = vertex (co (φ ⟨q, hqU⟩)).1 :=
      co.injective (by rw [co_vertex]; exact Prod.ext rfl h5)
    have h7 : q ∈ pull φ (interior (spear v R)) := hint ▸ hqi
    have h8 := h7.2
    rw [h6] at h8
    exact ⟨hqU, _, (vertex_mem_interior hR).1 h8, h6.symm⟩
  · rintro ⟨hqU, t, ht, h⟩
    have h1 := ray_mem hM hR hφ hint hpU hp hp0 (le_of_lt (show v < t from ht))
    have h2 : φ.symm ⟨vertex t, vertex_mem_spear hR.le (le_of_lt ht)⟩ = ⟨q, hqU⟩ := by
      rw [Homeomorph.symm_apply_eq]; exact Subtype.ext h
    rw [h2] at h1
    refine ⟨by rw [hΔ.eq_of_mem hpΔ]; exact h1.1, h1.2, ?_⟩
    rintro rfl
    rw [hp] at h
    have := congrArg (fun x => (co x).1) h
    simp only [co_vertex] at this
    exact (ne_of_gt (show v < t from ht)) this

/-- **What a spear neighbourhood is, in full**: for one `v` and one `φ`, all at once: `U` is closed, its interior is
`φ⁻¹{r < 2(τ − v), r < R}`, its boundary is the head and the shaft, and `]p, +∞[` is `φ⁻¹{(t, 0, 0) : t > v}`. -/
theorem IsSpearNbhd.structure_eq (hM : IsSpacetime C) (h : IsSpearNbhd C Δ p R U) :
    ∃ (v : ℝ) (φ : U ≃ₜ spear v R), IsSingIso φ ∧ (∃ h : p ∈ U, (φ ⟨p, h⟩ : Mod0) = vertex v) ∧ IsClosed U ∧
      interior U = pull φ {x | E0.rad (co x) < 2 * ((co x).1 - v) ∧ E0.rad (co x) < R} ∧
      frontier U = pull φ (head v R ∪ shaft v R) ∧ openRay C Δ p = pull φ (vertex '' Ioi v) := by
  obtain ⟨v, φ, hφ, ⟨hpU, hp⟩, hfr⟩ := h.iso
  obtain ⟨h1, h2⟩ := (frontier_eq_iff h.pos φ).1 hfr
  exact ⟨v, φ, hφ, ⟨hpU, hp⟩, h1, by rw [← interior_spear h.pos]; exact h2, hfr,
    openRay_eq hM h.isBTZLine h.mem h.pos h.mem_nhdsSet hφ h2 hpU hp⟩

end Spear

/-! ## 6. Spear neighbourhoods given by a chart -/

section OfChart

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {W : Opens Mod0} {f : W → M} {v R : ℝ}

/-- `f(T)`, for `T ⊆ 𝔼₀` in the domain `W` of `f`. -/
def img (f : W → M) (T : Set Mod0) : Set M := f '' (Subtype.val ⁻¹' T)

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem exists_homeo (ho : IsOpenEmbedding f) {T : Set Mod0} (hT : T ⊆ W) :
    ∃ φ : img f T ≃ₜ T, ∀ s : img f T, f ⟨φ s, hT (φ s).2⟩ = s := by
  have hg : IsEmbedding (fun t : T => f ⟨t, hT t.2⟩) := ho.isEmbedding.comp (IsEmbedding.inclusion hT)
  have hr : range (fun t : T => f ⟨t, hT t.2⟩) = img f T := by
    ext q
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, t.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  refine ⟨(hg.toHomeomorph.trans (Homeomorph.setCongr hr)).symm, fun s => ?_⟩
  exact congrArg Subtype.val ((hg.toHomeomorph.trans (Homeomorph.setCongr hr)).apply_symm_apply s)

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem interior_img (ho : IsOpenEmbedding f) (T : Set Mod0) : interior (img f T) = img f (interior T) := by
  have h1 : (Subtype.val ⁻¹' interior T : Set W) = interior (Subtype.val ⁻¹' T) :=
    W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage continuous_subtype_val T
  have h2 : f ⁻¹' interior (img f T) = interior (Subtype.val ⁻¹' T) := by
    rw [ho.isOpenMap.preimage_interior_eq_interior_preimage ho.continuous, img, preimage_image_eq _ ho.injective]
  rw [show img f (interior T) = f '' (Subtype.val ⁻¹' interior T) from rfl, h1, ← h2, image_preimage_eq_inter_range,
    inter_eq_left.2]
  exact interior_subset.trans (image_subset_range _ _)

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem img_eq_pull {T : Set Mod0} (hT : T ⊆ W) (ho : IsOpenEmbedding f) {φ : img f T ≃ₜ T}
    (hφ : ∀ s : img f T, f ⟨φ s, hT (φ s).2⟩ = s) {A : Set Mod0} (hA : A ⊆ T) : img f A = pull φ A := by
  have key : ∀ (w : W) (h : f w ∈ img f T), (φ ⟨f w, h⟩ : Mod0) = w := fun w h =>
    congrArg Subtype.val (ho.injective (hφ ⟨f w, h⟩))
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h : f w ∈ img f T := ⟨w, hA hw, rfl⟩
    exact ⟨h, by rw [key w h]; exact hw⟩
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    rw [key] at h; exact ⟨w, h, rfl⟩

/-- The inverse of `f`, in the coordinates of `𝔼₀`, is a chart of `M`. -/
theorem exists_chart_of_map (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f) (hW : (W : Set Mod0).Nonempty) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ e.source = range f ∧ e.target = {x | co.symm x ∈ W} ∧
      ∀ w : W, e (f w) = co w ∧ e.symm (co w) = f w := by
  set O : Opens M := ⟨range f, ho.isOpen_range⟩
  set κ : W ≃ₜ O := ho.isEmbedding.toHomeomorph
  have hκ : IsAEMorphism 𝐆 𝐗 κ := isAEMorphism_of_val_comp O hf
  haveI : LocallyConnectedSpace W := W.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  haveI : LocallyConnectedSpace O := κ.symm.isOpenEmbedding.locallyConnectedSpace
  have hi : IsAEMorphism 𝐆 𝐗 (fun x : O => ((κ.symm x : W) : Mod0)) :=
    IsAEMorphismOf.comp (isAEMorphism_opensSingular_val W) (IsAEMorphism.symm_of_homeomorph (φ := κ) hκ)
  have hio : IsOpenEmbedding (fun x : O => ((κ.symm x : W) : Mod0)) :=
    W.isOpen.isOpenEmbedding_subtypeVal.comp κ.symm.isOpenEmbedding
  obtain ⟨w₀, hw₀⟩ := hW
  obtain ⟨e, he, hs, h2⟩ := exists_isEChart (a := none) hio hi (x := f ⟨w₀, hw₀⟩) (show _ ∈ O from ⟨_, rfl⟩)
  have h3 : ∀ w : W, e (f w) = co w := fun w => by
    have := h2 (κ w)
    rw [κ.symm_apply_apply] at this
    exact this
  have h4 : ∀ w : W, f w ∈ e.source := fun w => by rw [hs]; exact ⟨w, rfl⟩
  refine ⟨e, he, hs, ?_, fun w => ⟨h3 w, by rw [← h3 w, e.left_inv (h4 w)]⟩⟩
  ext x
  constructor
  · intro hx
    have h5 := e.map_target hx
    rw [hs] at h5
    obtain ⟨w, hw⟩ := h5
    have h6 := h3 w
    rw [hw, e.right_inv hx] at h6
    show co.symm x ∈ W
    rw [h6, co.symm_apply_apply]; exact w.2
  · intro hx
    have h5 := h3 ⟨co.symm x, hx⟩
    rw [co.apply_symm_apply] at h5
    rw [← h5]; exact e.map_source (h4 _)

/-- A chart whose domain contains a spear gives a singular isomorphism onto it. -/
theorem exists_isSingIso (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f) (hR : 0 < R) (hW : spear v R ⊆ W) :
    ∃ φ : img f (spear v R) ≃ₜ spear v R, IsSingIso φ ∧ (∀ s, f ⟨φ s, hW (φ s).2⟩ = s) ∧
      (∃ h : f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩ ∈ img f (spear v R), (φ ⟨_, h⟩ : Mod0) = vertex v) ∧
      interior (img f (spear v R)) = pull φ (interior (spear v R)) := by
  obtain ⟨φ, hφ⟩ := exists_homeo ho hW
  have h : f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩ ∈ img f (spear v R) := ⟨_, vertex_mem_spear hR.le le_rfl, rfl⟩
  refine ⟨φ, isSingIso_restrict hf ho hW (isPortly_interior_spear v hR) φ hφ, hφ, ⟨h, ?_⟩, ?_⟩
  · exact congrArg Subtype.val (ho.injective (hφ ⟨_, h⟩))
  · rw [interior_img ho]; exact img_eq_pull hW ho hφ interior_subset

/-- The image of a vertex is a BTZ point. -/
theorem map_vertex_mem (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f) {t : ℝ} (ht : vertex t ∈ W) :
    f ⟨vertex t, ht⟩ ∈ singType M 0 := by
  obtain ⟨e, he, hs, -, h⟩ := exists_chart_of_map hf ho ⟨_, ht⟩
  have h1 : f ⟨vertex t, ht⟩ ∈ e.source := by rw [hs]; exact ⟨_, rfl⟩
  refine ⟨(he.mem_sing_iff none_ne_twoPi h1).2 ?_, hasType_of_isEChart he h1⟩
  rw [(h ⟨vertex t, ht⟩).1, co_vertex]

/-- **In a globally hyperbolic `M` the image of a spear by a chart is closed**, so the sentence on the boundary holds. -/
theorem isClosed_img (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f)
    (hR : 0 < R) (hW : spear v R ⊆ W) : IsClosed (img f (spear v R)) := by
  haveI := hM.t2
  have hT := (singularFlatAxioms hM).tarentin
  obtain ⟨e, he, -, htar, he'⟩ := exists_chart_of_map hf ho ⟨_, hW (vertex_mem_spear hR.le le_rfl)⟩
  have himg : ∀ A ⊆ E0Spear.spear v R, img f (co ⁻¹' A) = e.symm '' A := fun A hA => by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨co w, hw, (he' w).2⟩
    · rintro ⟨x, hx, rfl⟩
      have h1 : co.symm x ∈ W := hW (show co (co.symm x) ∈ _ by rw [co.apply_symm_apply]; exact hA hx)
      refine ⟨⟨_, h1⟩, show co (co.symm x) ∈ A by rwa [co.apply_symm_apply], ?_⟩
      rw [← (he' ⟨_, h1⟩).2]; simp
  have hStar : E0Spear.spear v R ⊆ e.target := fun x hx => by
    rw [htar]; exact hW (show co (co.symm x) ∈ _ by rw [co.apply_symm_apply]; exact hx)
  rw [spear, himg _ subset_rfl]
  set S := E0Spear.spear v R with hS
  set O : Opens E0 := ⟨e.target, e.open_target⟩
  set A : ℝ → Set M := fun T => e.symm '' (S ∩ {x | x.1 ≤ T}) with hAdef
  set B : ℝ → Set M := fun T => e.symm '' (S ∩ {x | T ≤ x.1}) with hBdef
  have hA : ∀ T, IsClosed (A T) := fun T =>
    ((E0Spear.isCompact_spear_inter_le v R T).image_of_continuousOn
      (e.continuousOn_symm.mono (inter_subset_left.trans hStar))).isClosed
  have hAS : ∀ T, A T ⊆ e.symm '' S := fun T => image_mono inter_subset_left
  have hAB : ∀ T, e.symm '' S = A T ∪ B T := by
    intro T
    simp only [hAdef, hBdef, ← image_union, ← inter_union_distrib_left]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_union, mem_setOf_eq, iff_self_and]
    intro _; exact le_total _ _
  have hB : ∀ s, 0 ≤ s → B (v + s + R / 2) ⊆ C.Jplus ⊤ {e.symm (v + s, 0)} := by
    rintro s hs _ ⟨x, hx, rfl⟩
    have h1 : ((v + s, 0) : E0) ∈ S := E0Spear.axis_mem_spear hR.le (by linarith)
    refine Causal.Precausality.mem_Jplus_singleton.2 (le_of_chart hM he (O := O) subset_rfl (hStar h1) (hStar hx.1)
      (E0Spear.le_of_le_top_of_mem_spear hStar h1 hx.1 ?_))
    rw [E0.le_top_iff, E0.le_axis_iff rfl]
    have h2 := hx.1.2
    have h3 : v + s + R / 2 ≤ x.1 := hx.2
    simp only [E0.fcoord]; linarith
  refine isClosed_of_closure_subset fun m hm => ?_
  by_contra hmS
  have hmB : ∀ s, 0 ≤ s → C.le ⊤ (e.symm (v + s, 0)) m := by
    intro s hs
    rw [hAB (v + s + R / 2), closure_union, (hA _).closure_eq] at hm
    rcases hm with hm | hm
    · exact absurd (hAS _ hm) hmS
    · have := closure_minimal (hB s hs) (hG.isClosed_Jplus_singleton hT _) hm
      simpa using this
  have hax : ∀ t, v ≤ t → ((t, 0) : E0) ∈ e.target := fun t ht => hStar (E0Spear.axis_mem_spear hR.le ht)
  have hmono : ∀ s t, v ≤ s → s ≤ t → C.le ⊤ (e.symm ((s, 0) : E0)) (e.symm ((t, 0) : E0)) := fun s t hs hst =>
    le_of_axis hM he hst fun x hx => hax x (hs.trans hx.1)
  obtain ⟨q', hq'⟩ := E0AbsMax.Mixed.exists_tendsto_of_monotone_gh hT hG hmono (hG.2 (e.symm ((v, 0) : E0)) m)
    fun t ht => Causal.Causality.mem_diamond.2 ⟨hmono v t le_rfl ht, by
      have := hmB (t - v) (by linarith)
      rwa [add_sub_cancel] at this⟩
  exact axis_noLimit hM.isEManifold he hax q' hq'

/-- **In a causal `M` the image of a spear by a chart is a neighbourhood of `]p, +∞[`**, `p` the image of the vertex: the ray of the
chart is the whole future of `p` on its BTZ line. -/
theorem openRay_subset (hM : IsSpacetime C) (hC : C.IsCausal) (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f)
    (hR : 0 < R) (hW : spear v R ⊆ W) :
    openRay C (connectedComponentIn (Sing 𝐆 𝐗 M) (f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩))
      (f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩) ⊆ interior (img f (spear v R)) := by
  set p := f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩ with hpdef
  have hp0 : p ∈ singType M 0 := map_vertex_mem hf ho _
  obtain ⟨e, he, -, htar, he'⟩ := exists_chart_of_map hf ho ⟨_, hW (vertex_mem_spear hR.le le_rfl)⟩
  have hax : ∀ t, v ≤ t → ((t, 0) : E0) ∈ e.target := fun t ht => by
    rw [htar]; exact hW (vertex_mem_spear hR.le ht)
  have hav : e.symm ((v, 0) : E0) = p := by
    have := (he' ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩).2
    rwa [co_vertex] at this
  have hai : ∀ t, v < t → e.symm ((t, 0) : E0) ∈ interior (img f (spear v R)) := fun t ht => by
    have := (he' ⟨vertex t, hW (vertex_mem_spear hR.le ht.le)⟩).2
    rw [co_vertex] at this
    rw [this, interior_img ho]
    exact ⟨_, (vertex_mem_interior hR).2 ht, rfl⟩
  have haS : ∀ t, v ≤ t → e.symm ((t, 0) : E0) ∈ Sing 𝐆 𝐗 M := fun t ht =>
    (he.mem_sing_iff none_ne_twoPi (e.map_target (hax t ht))).2 (by rw [e.right_inv (hax t ht)])
  obtain ⟨γ, hγ0, hγe, hγi, hγr⟩ := exists_line hM hp0.1
  have hγe := hγe hC
  -- the ray, extended by a constant, read on the line
  set a : ℝ → M := fun t => e.symm ((max t v, 0) : E0) with ha
  have hac : Continuous a := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact ContinuousAt.comp (f := fun t : ℝ => ((max t v, 0) : E0)) (e.continuousAt_symm (hax _ (le_max_right _ _)))
      ((continuous_id.max continuous_const).prodMk continuous_const).continuousAt
  have haΔ : ∀ t, a t ∈ range γ := fun t => by
    rw [hγr]
    exact (isPreconnected_range hac).subset_connectedComponentIn ⟨v, by simp only [ha, max_self]; exact hav⟩
      (by rintro _ ⟨t, rfl⟩; exact haS _ (le_max_right _ _)) ⟨t, rfl⟩
  choose β hβ using haΔ
  have hβc : Continuous β := by
    rw [hγe.isEmbedding.continuous_iff, show γ ∘ β = a from funext hβ]; exact hac
  have hγle : ∀ s t, s ≤ t → C.le ⊤ (γ s) (γ t) := fun s t hst => hγi.1.le_of_le (mem_univ _) (mem_univ _) hst
  have hβm : Monotone β := by
    intro s t hst
    by_contra hlt
    push Not at hlt
    have h1 : C.le ⊤ (γ (β s)) (γ (β t)) := by
      rw [hβ, hβ]
      exact le_of_axis hM he (max_le_max_right v hst) fun x hx => hax x ((le_max_right _ _).trans hx.1)
    exact (ne_of_gt hlt) (hγe.injective (hC h1 (hγle _ _ hlt.le)))
  have hβv : β v = 0 := hγe.injective (by rw [hβ, hγ0]; simp only [ha, max_self]; exact hav)
  rintro q ⟨hqΔ, hpq, hqp⟩
  rw [← hγr] at hqΔ
  obtain ⟨s, rfl⟩ := hqΔ
  have hs : 0 < s := by
    by_contra h
    push Not at h
    have := hγle s 0 h
    rw [hγ0] at this
    exact hqp (hC this hpq)
  by_cases hb : ∃ T, s ≤ β T
  · obtain ⟨T, hT⟩ := hb
    have hvT : v ≤ T := by
      by_contra h
      have := hβm (le_of_lt (not_le.1 h))
      rw [hβv] at this; linarith
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hvT hβc.continuousOn ⟨by rw [hβv]; exact hs.le, hT⟩
    have hvt : v < t := lt_of_le_of_ne ht.1 fun h => by rw [← h, hβv] at hts; exact hs.ne hts
    rw [← hts, hβ]
    exact hai _ (lt_max_of_lt_left hvt)
  · push Not at hb
    exfalso
    have h1 := tendsto_atTop_ciSup hβm ⟨s, by rintro _ ⟨t, rfl⟩; exact (hb t).le⟩
    have h2 := (hγe.continuous.tendsto _).comp h1
    refine axis_noLimit hM.isEManifold he hax _ (h2.congr' ?_)
    filter_upwards [eventually_ge_atTop v] with t ht
    show γ (β t) = _
    rw [hβ]; simp only [ha, max_eq_left ht]

/-- **A chart whose domain contains the spear, in a causal `M`: the image of the spear is a spear neighbourhood as soon as it is closed.** -/
theorem isSpearNbhd_of_chart_of_isClosed (hM : IsSpacetime C) (hC : C.IsCausal) (hf : IsAEMorphism 𝐆 𝐗 f)
    (ho : IsOpenEmbedding f) (hR : 0 < R) (hW : spear v R ⊆ W) (hcl : IsClosed (img f (spear v R))) :
    IsSpearNbhd C (connectedComponentIn (Sing 𝐆 𝐗 M) (f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩))
      (f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩) R (img f (spear v R)) := by
  have hp0 := map_vertex_mem hf ho (hW (vertex_mem_spear hR.le le_rfl))
  obtain ⟨φ, h1, -, h2, h3⟩ := exists_isSingIso hf ho hR hW
  exact ⟨⟨_, hp0, rfl⟩, mem_connectedComponentIn hp0.1, hR,
    subset_interior_iff_mem_nhdsSet.1 (openRay_subset hM hC hf ho hR hW), v, φ, h1, h2, (frontier_eq_iff hR φ).2 ⟨hcl, h3⟩⟩

/-- **In a globally hyperbolic `𝔼_{≥0}`-manifold, the image of a spear of `𝔼₀` by a chart is a spear neighbourhood**: that it is a
neighbourhood of `]p, +∞[` and that its boundary is the head and the shaft are then theorems. -/
theorem isSpearNbhd_of_chart (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hf : IsAEMorphism 𝐆 𝐗 f)
    (ho : IsOpenEmbedding f) (hR : 0 < R) (hW : spear v R ⊆ W) :
    IsSpearNbhd C (connectedComponentIn (Sing 𝐆 𝐗 M) (f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩))
      (f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩) R (img f (spear v R)) :=
  isSpearNbhd_of_chart_of_isClosed hM hG.1 hf ho hR hW (isClosed_img hM hG hf ho hR hW)

/-- **A chart whose domain contains the blunt spear gives a blunt spear neighbourhood** of an `𝔼_{>0}`-manifold. -/
theorem isBluntSpearNbhd_of_chart (hM : BTZType.IsEManifold M {β | 0 < β}) (hf : IsAEMorphism 𝐆 𝐗 f) (ho : IsOpenEmbedding f)
    (hR : 0 < R) (hW : bspear v R ⊆ W) : IsBluntSpearNbhd R (img f (bspear v R)) := by
  obtain ⟨φ, hφ⟩ := exists_homeo ho hW
  exact (isBluntSpearNbhd_iff hM).2 ⟨hR, v, φ, isSingIso_restrict hf ho hW (isPortly_interior_bspear v hR) φ hφ⟩

end OfChart

/-! ## 7. The vertex can be prescribed; the radius, the head and the shaft are those of `U` -/

section Normal

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {Δ : Set M} {p : M} {v R : ℝ} {U : Set M}

/-- The isometry `(τ, r, θ) ↦ (τ + t₀, r, θ + θ₀)` of `𝔼₀`. -/
theorem co_isomE (t₀ θ₀ : ℝ) (x : Mod0) :
    (co (isomE none t₀ θ₀ x)).1 = (co x).1 + t₀ ∧ E0.rad (co (isomE none t₀ θ₀ x)) = E0.rad (co x) := by
  have h := eCoord_isomE none t₀ θ₀ x
  constructor
  · exact congrArg Prod.fst h
  · show ‖(eCoord none (isomE none t₀ θ₀ x)).2‖ = ‖(eCoord none x).2‖
    rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem isomE_mem_spear (t₀ θ₀ v R : ℝ) (x : Mod0) : x ∈ spear v R ↔ isomE none t₀ θ₀ x ∈ spear (v + t₀) R := by
  obtain ⟨h1, h2⟩ := co_isomE t₀ θ₀ x
  rw [mem_spear, mem_spear, h1, h2, add_sub_add_right_eq_sub]

theorem isomE_mem_head (t₀ θ₀ v R : ℝ) (x : Mod0) : x ∈ head v R ↔ isomE none t₀ θ₀ x ∈ head (v + t₀) R := by
  obtain ⟨h1, h2⟩ := co_isomE t₀ θ₀ x
  rw [mem_head_iff, mem_head_iff, h1, h2, add_sub_add_right_eq_sub]

theorem isomE_mem_shaft (t₀ θ₀ v R : ℝ) (x : Mod0) : x ∈ shaft v R ↔ isomE none t₀ θ₀ x ∈ shaft (v + t₀) R := by
  obtain ⟨h1, h2⟩ := co_isomE t₀ θ₀ x
  rw [mem_shaft_iff, mem_shaft_iff, h1, h2, add_right_comm, add_le_add_iff_right]

/-- A singular isomorphism followed by an isometry of `𝔼₀`. -/
theorem IsSingIso.trans_isomE {T T' : Set Mod0} {φ : U ≃ₜ T} (hφ : IsSingIso φ) (t₀ θ₀ : ℝ)
    (h : ∀ x, x ∈ T ↔ isomE none t₀ θ₀ x ∈ T') : IsSingIso (φ.trans ((isomE none t₀ θ₀).subtype h)) := by
  set k := isomE none t₀ θ₀ with hk
  have hkm : IsAEMorphism 𝐆 𝐗 k := isAEMorphism_isomE none_ne_twoPi t₀ θ₀
  set K : T ≃ₜ T' := k.subtype h with hK
  have hKv : ∀ x : T, (K x : Mod0) = k x := fun x => rfl
  have hT' : T' = k '' T := by
    ext y
    constructor
    · intro hy; exact ⟨k.symm y, (h _).2 (by rwa [k.apply_symm_apply]), k.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩; exact (h x).1 hx
  obtain ⟨P, Q, hP, hQ, hm, h1, h2, h3⟩ := hφ
  refine ⟨P, K.symm ⁻¹' Q, hP, isPortly_preimage K.symm hQ, fun x hx => by
    show K.symm (K (φ x)) ∈ Q; rw [K.symm_apply_apply]; exact hm hx, h1, fun y hy => ?_, fun x hx => ?_⟩
  · have h4 := h2 _ hy
    have h5 : (y : Mod0) = k (K.symm y) := by rw [← hKv, K.apply_symm_apply]
    rw [h5]
    refine ⟨?_, ?_⟩
    · have h6 : interior T' = k '' interior T := by rw [hT', k.image_interior]
      rw [h6]; exact ⟨_, h4.1, rfl⟩
    · exact (Set.ext_iff.1 (hkm.preimage_reg_sing k.isLocalHomeomorph).1 _).2 h4.2
  · obtain ⟨c, hc, c', hc', hx1, hx2, g, hg⟩ := h3 x hx
    obtain ⟨c₁, hc₁, c₂, hc₂, hy1, hy2, g₁, hg₁⟩ := exists_charts hkm k.isOpenEmbedding (h2 _ (hm hx)).2
    obtain ⟨g₂, hg₂⟩ := eventually_chart_eq hc' hc₁ hx2 hy1
    refine ⟨c, hc, c₂, hc₂, hx1, hy2, g₁ * g₂ * g, ?_⟩
    have hcont : ContinuousAt (fun y : U => (φ y : Mod0)) x := (continuous_subtype_val.comp φ.continuous).continuousAt
    filter_upwards [hg, hcont.eventually hg₁, hcont.eventually hg₂] with y k1 k2 k3
    show c₂ (k (φ y)) = _
    rw [k2, k3, k1, mul_smul, mul_smul]

/-- **The number `v` of the vertex `(v, 0, 0)` can be prescribed**: with `v₀ = −2R` it is the printed `φ(p) = (−2R, 0, 0)`. -/
theorem isSpearNbhd_iff_vertex (v₀ : ℝ) : IsSpearNbhd C Δ p R U ↔ IsBTZLine Δ ∧ p ∈ Δ ∧ 0 < R ∧ U ∈ 𝓝ˢ (openRay C Δ p) ∧
    ∃ φ : U ≃ₜ spear v₀ R, IsSingIso φ ∧ (∃ h : p ∈ U, (φ ⟨p, h⟩ : Mod0) = vertex v₀) ∧
      frontier U = pull φ (head v₀ R ∪ shaft v₀ R) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, v, φ, h5, ⟨hp, h6⟩, h7⟩
    have hv : v + (v₀ - v) = v₀ := by ring
    have hk : ∀ x, x ∈ spear v R ↔ isomE none (v₀ - v) 0 x ∈ spear v₀ R := fun x => by
      rw [isomE_mem_spear (v₀ - v) 0 v R x, hv]
    refine ⟨h1, h2, h3, h4, _, h5.trans_isomE (v₀ - v) 0 hk, ⟨hp, ?_⟩, ?_⟩
    · show isomE none (v₀ - v) 0 (φ ⟨p, hp⟩) = _
      rw [h6]
      refine co.injective ?_
      rw [co_vertex]
      obtain ⟨h8, h9⟩ := co_isomE (v₀ - v) 0 (vertex v)
      rw [co_vertex] at h8 h9
      refine Prod.ext (by rw [h8]; ring) ?_
      have : ‖(co (isomE none (v₀ - v) 0 (vertex v))).2‖ = 0 := by
        rw [show ‖(co (isomE none (v₀ - v) 0 (vertex v))).2‖ = _ from h9]; simp [E0.rad]
      exact norm_eq_zero.1 this
    · rw [h7]
      ext q
      refine exists_congr fun hq => ?_
      refine or_congr ((isomE_mem_head (v₀ - v) 0 v R _).trans ?_) ((isomE_mem_shaft (v₀ - v) 0 v R _).trans ?_) <;>
      · rw [hv]; exact Iff.rfl
  · rintro ⟨h1, h2, h3, h4, φ, h⟩; exact ⟨h1, h2, h3, h4, v₀, φ, h⟩

/-- **« The former is called the head and the latter the shaft of `U` » (l.617) depends on `U` only**, and so does the radius: two
isomorphisms `φ`, `φ'` as in the definition give the same `R`, the same head and the same shaft. -/
theorem head_shaft_unique [LocallyConnectedSpace M] {v v' R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {φ : U ≃ₜ spear v R}
    {φ' : U ≃ₜ spear v' R'} (hφ : IsSingIso φ) (hφ' : IsSingIso φ') (hint : interior U = pull φ (interior (spear v R)))
    (hint' : interior U = pull φ' (interior (spear v' R'))) :
    R = R' ∧ pull φ (head v R) = pull φ' (head v' R') ∧ pull φ (shaft v R) = pull φ' (shaft v' R') := by
  set O : Opens Mod0 := ⟨interior (spear v R), isOpen_interior⟩ with hO
  set V : Opens M := ⟨interior U, isOpen_interior⟩ with hV
  have hOV : ∀ x : O, (φ.symm ⟨x, interior_subset x.2⟩ : M) ∈ interior U := fun x => by
    rw [hint]; exact symm_mem_pull φ x.2
  -- `φ' ∘ φ⁻¹` on the interior of the spear
  set F₀ : O → V := fun x => ⟨φ.symm ⟨x, interior_subset x.2⟩, hOV x⟩ with hF₀
  set F : O → Mod0 := fun x => (φ' (φ.symm ⟨x, interior_subset x.2⟩) : Mod0) with hF
  haveI : LocallyConnectedSpace O := O.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hF₀m : IsAEMorphism 𝐆 𝐗 F₀ := isAEMorphism_of_val_comp V (hφ.symm.isAEMorphism_restrict (O := O) interior_subset)
  have hF₁m := hφ'.isAEMorphism_restrict (O := V) interior_subset
  have hFm : IsAEMorphism 𝐆 𝐗 F :=
    IsAEMorphismOf.comp (f' := fun x : V => (φ' ⟨x, interior_subset x.2⟩ : Mod0)) (f := F₀) hF₁m hF₀m
  have hFr : range F = interior (spear v' R') := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h1 : (φ.symm ⟨x, interior_subset x.2⟩ : M) ∈ pull φ' (interior (spear v' R')) := by rw [← hint']; exact hOV x
      exact h1.2
    · intro hy
      have h1 : (φ'.symm ⟨y, interior_subset hy⟩ : M) ∈ pull φ (interior (spear v R)) := by
        rw [← hint, hint']; exact symm_mem_pull φ' hy
      exact ⟨⟨_, h1.2⟩, by simp [hF]⟩
  have hFo : IsOpenEmbedding F := by
    refine ⟨(IsEmbedding.subtypeVal.comp (φ.symm.trans φ').isEmbedding).comp (IsEmbedding.inclusion interior_subset), ?_⟩
    rw [hFr]; exact isOpen_interior
  have hOc : IsConnected (O : Set Mod0) := by
    refine ⟨⟨_, (vertex_mem_interior hR).2 (lt_add_one v)⟩, ?_⟩
    have h1 : (univ : Set (spear v R)) ∩ Subtype.val ⁻¹' interior (spear v R) = Subtype.val ⁻¹' interior (spear v R) :=
      univ_inter _
    have h2 : IsPreconnected (univ : Set (spear v R)) := by
      have h3 : spear v R = shear ⁻¹' (Ici v ×ˢ Metric.closedBall (0 : ℂ) R) := by
        ext x
        show _ ↔ _ ∧ _
        rw [Metric.mem_closedBall, dist_zero_right]; exact Iff.rfl
      rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe, h3, ← shear.image_symm]
      exact (((convex_Ici v).prod (convex_closedBall _ _)).isPreconnected).image _ shear.symm.continuous.continuousOn
    have h4 := (isPortly_interior_spear v hR).isPreconnected_inter isOpen_univ h2
    rw [h1, ← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_eq_right.2 interior_subset] at h4
    exact h4
  obtain ⟨t₀, θ₀, hk⟩ := BTZIsom.btzprop_isom_e0 O hOc
    ⟨_, (vertex_mem_interior hR).2 (lt_add_one v), mem_sing_iff0.2 (by rw [co_vertex])⟩ F hFm hFo.isLocalHomeomorph
  -- by continuity, on the whole spear
  have hall : ∀ q : U, (φ' q : Mod0) = isomE none t₀ θ₀ (φ q) := by
    have h1 : (fun x : spear v R => (φ' (φ.symm x) : Mod0)) = fun x : spear v R => isomE none t₀ θ₀ x := by
      refine Continuous.ext_on (isPortly_interior_spear v hR).dense
        (continuous_subtype_val.comp (φ'.continuous.comp φ.symm.continuous))
        ((isomE none t₀ θ₀).continuous.comp continuous_subtype_val) fun x hx => ?_
      exact hk ⟨(x : Mod0), hx⟩
    intro q
    have h2 := congrFun h1 (φ q)
    simp only [φ.symm_apply_apply] at h2
    exact h2
  have hsp : spear v' R' = spear (v + t₀) R := by
    ext y
    constructor
    · intro hy
      have h1 := hall (φ'.symm ⟨y, hy⟩)
      rw [φ'.apply_symm_apply] at h1
      show y ∈ _
      rw [show y = _ from h1, ← isomE_mem_spear]; exact (φ _).2
    · intro hy
      have h1 : (isomE none t₀ θ₀).symm y ∈ spear v R := by
        rw [isomE_mem_spear t₀ θ₀, Homeomorph.apply_symm_apply]; exact hy
      have h2 := hall (φ.symm ⟨_, h1⟩)
      rw [φ.apply_symm_apply, Homeomorph.apply_symm_apply] at h2
      rw [← h2]; exact (φ' _).2
  obtain ⟨rfl, rfl⟩ := (spear_eq_iff hR' hR).1 hsp
  refine ⟨rfl, ?_, ?_⟩ <;>
  · ext q
    refine exists_congr fun hq => ?_
    rw [hall]
    first | exact isomE_mem_head t₀ θ₀ v _ _ | exact isomE_mem_shaft t₀ θ₀ v _ _

end Normal

/-! ## 8. The regular part, instances -/

section Instances

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- `reg_{>0}(M)`, an open subset, is an `𝔼_{>0}`-manifold. -/
theorem isEManifold_regType (hM : IsSpacetime C) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    BTZType.IsEManifold O {β | 0 < β} := by
  have h1 := isSpacetime_opens hM O ((singularFlatAxioms hM).causallyArcConnected.absolutelyMinimalOn_all O)
  intro x hx
  obtain ⟨α, hα, hxα⟩ := h1.isEManifold x hx
  rcases (show 0 ≤ α from hα).lt_or_eq with h0 | rfl
  · exact ⟨α, h0, hxα⟩
  · have h3 : (x : M) ∈ singType M 0 :=
      mem_singType_image (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal ⟨hx, hxα⟩
    have h4 : (x : M) ∈ (O : Set M) := x.2
    rw [hO, regType_pos_eq hM.isEManifold] at h4
    exact absurd h3 h4

/-- **The regular part of a spear neighbourhood is a blunt spear neighbourhood** of `M* = reg_{>0}(M)`, for a spear given by a chart. -/
theorem isBluntSpearNbhd_regType (hM : IsSpacetime C) {W : Opens Mod0} {f : W → M} (hf : IsAEMorphism 𝐆 𝐗 f)
    (ho : IsOpenEmbedding f) {v R : ℝ} (hR : 0 < R) (hW : spear v R ⊆ W) {O : Opens M}
    (hO : (O : Set M) = regType M {β | 0 < β}) : IsBluntSpearNbhd R (Subtype.val ⁻¹' img f (spear v R) : Set O) := by
  rw [regType_pos_eq hM.isEManifold] at hO
  have hreg : ∀ w : W, f w ∈ O ↔ (w : Mod0) ∈ Reg 𝐆 𝐗 Mod0 := fun w => by
    rw [← SetLike.mem_coe, hO]
    constructor
    · intro h
      by_contra h'
      obtain ⟨t, ht⟩ := (sing_eq_range_vertex ▸ (show (w : Mod0) ∈ Sing 𝐆 𝐗 Mod0 from h') : (w : Mod0) ∈ range vertex)
      have h1 : vertex t ∈ W := ht ▸ w.2
      have h2 : (⟨vertex t, h1⟩ : W) = w := Subtype.ext ht
      exact h (h2 ▸ map_vertex_mem hf ho h1)
    · intro h h'
      have h1 : w ∈ Reg 𝐆 𝐗 W := by rw [reg_opensSingular]; exact h
      exact h'.1 ((Set.ext_iff.1 (hf.preimage_reg_sing ho.isLocalHomeomorph).1 w).2 h1)
  set W' : Opens Mod0 := W ⊓ ⟨Reg 𝐆 𝐗 Mod0, isOpen_reg 𝐆 𝐗 Mod0⟩ with hW'
  set j : W' → W := fun w => ⟨w, w.2.1⟩ with hj
  set f' : W' → O := fun w => ⟨f (j w), (hreg _).2 w.2.2⟩ with hf'
  haveI : LocallyConnectedSpace W' := W'.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hjo : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.inclusion inf_le_left, ?_⟩
    convert W'.isOpen.preimage (continuous_subtype_val (p := (· ∈ W))) using 1
    ext w
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  have hjm : IsAEMorphism 𝐆 𝐗 j := isAEMorphism_of_val_comp W (isAEMorphism_opensSingular_val W')
  have hfj : IsAEMorphism 𝐆 𝐗 (f ∘ j) := IsAEMorphismOf.comp hf hjm
  have hf'm : IsAEMorphism 𝐆 𝐗 f' := isAEMorphism_of_val_comp O hfj
  have hf'o : IsOpenEmbedding f' :=
    IsOpenEmbedding.of_comp _ O.isOpen.isOpenEmbedding_subtypeVal (ho.comp hjo)
  have hsub : bspear v R ⊆ W' := fun x hx => ⟨hW hx.1, hx.2⟩
  have h1 := isBluntSpearNbhd_of_chart (isEManifold_regType hM (hO.trans (regType_pos_eq hM.isEManifold).symm)) hf'm hf'o hR hsub
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨w, hw, hx⟩
    have h2 : (w : Mod0) ∈ Reg 𝐆 𝐗 Mod0 := (hreg w).1 (by rw [hx]; exact x.2)
    exact ⟨⟨w, w.2, h2⟩, ⟨hw, h2⟩, Subtype.ext hx⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨j w, hw.1, rfl⟩

attribute [local instance] sumStructure

/-- **An instance with a massive particle in the same manifold.** For `α > 0`, `α ≠ 2π`: the globally hyperbolic
`𝔼_{≥0}`-manifold `N = 𝔼_α ⊔ 𝔼₀` has points of type `α` and points of type `0`, and around its BTZ line it has spear neighbourhoods
of every vertex `p` and every radius `R > 0`; `N* = reg_{>0}(N)` is an `𝔼_{>0}`-manifold with points of type `α`, and the regular parts
of these spear neighbourhoods are blunt spear neighbourhoods of `N*`. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (O : Opens N),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ (singType N α).Nonempty ∧ (singType N 0).Nonempty ∧
      (O : Set N) = regType N {β | 0 < β} ∧ BTZType.IsEManifold O {β | 0 < β} ∧ (singType O α).Nonempty ∧
      ∀ p ∈ singType N 0, ∀ R : ℝ, 0 < R → ∃ U : Set N,
        IsSpearNbhd D (connectedComponentIn (Sing 𝐆 𝐗 N) p) p R U ∧
        (openRay D (connectedComponentIn (Sing 𝐆 𝐗 N) p) p).Nonempty ∧ U ≠ univ ∧
        IsBluntSpearNbhd R (Subtype.val ⁻¹' U : Set O) := by
  let a : AIdx := some ⟨α, h0⟩
  have ha : a ≠ twoPi := fun h => h2 (congrArg Subtype.val (Option.some_injective _ h))
  let D := E0.sumCausality (modelCausality a) (modelCausality none)
  have hD : IsSpacetime D := isSpacetime_sum (isSpacetime_model a) (isSpacetime_model none)
    (absolutelyMinimal_sum (isSpacetime_model a).4 (isSpacetime_model none).4)
  have hG : D.GloballyHyperbolic := globallyHyperbolic_sum (globallyHyperbolic_model a) (globallyHyperbolic_model none)
  haveI := hD.isEManifold.locallyConnectedSpace
  obtain ⟨x, hx⟩ := exists_mem_sing ha
  have hxα : (Sum.inl x : EAll a ⊕ Mod0) ∈ singType (EAll a ⊕ Mod0) α :=
    mem_singType_image isAEMorphism_inl IsOpenEmbedding.inl ⟨hx, hasType_model a x⟩
  have hinl : ∀ y : EAll a, (Sum.inl y : EAll a ⊕ Mod0) ∉ singType (EAll a ⊕ Mod0) 0 := fun y hy => by
    have h1 : BTZType.HasType α (Sum.inl y : EAll a ⊕ Mod0) := hasType_range (a := a) IsOpenEmbedding.inl isAEMorphism_inl y
    exact h0.ne' (h1.unique hy.1 hy.2)
  let f : (⊤ : Opens Mod0) → EAll a ⊕ Mod0 := fun w => Sum.inr (w : Mod0)
  haveI : LocallyConnectedSpace (⊤ : Opens Mod0) :=
    (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hf : IsAEMorphism 𝐆 𝐗 f := IsAEMorphismOf.comp isAEMorphism_inr (isAEMorphism_opensSingular_val (⊤ : Opens Mod0))
  have ho : IsOpenEmbedding f := IsOpenEmbedding.inr.comp (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨O, hO⟩ := exists_opens_regType hD
  have hOE := isEManifold_regType hD hO
  have hxO : (Sum.inl x : EAll a ⊕ Mod0) ∈ O := by
    rw [← SetLike.mem_coe, hO, regType_pos_eq hD.isEManifold]; exact hinl x
  refine ⟨EAll a ⊕ Mod0, _, _, D, O, hD, hG, ⟨_, hxα⟩, ⟨_, map_vertex_mem hf ho (t := 0) trivial⟩, hO, hOE, ?_, ?_⟩
  · have h1 : (⟨Sum.inl x, hxO⟩ : O) ∈ Sing 𝐆 𝐗 O := by rw [sing_opensSingular]; exact hxα.1
    obtain ⟨β, -, hβ⟩ := hOE _ h1
    have h3 := mem_singType_image (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal ⟨h1, hβ⟩
    obtain rfl := h3.2.unique h3.1 hxα.2
    exact ⟨_, h1, hβ⟩
  · rintro (y | y) hp R hR
    · exact absurd hp (hinl y)
    · have hy : y ∈ Sing 𝐆 𝐗 Mod0 :=
        (Set.ext_iff.1 (isAEMorphism_inr.preimage_reg_sing IsOpenEmbedding.inr.isLocalHomeomorph).2 y).1 hp.1
      rw [sing_eq_range_vertex] at hy
      obtain ⟨v, rfl⟩ := hy
      have hW : spear v R ⊆ (⊤ : Opens Mod0) := fun _ _ => trivial
      have h1 := isSpearNbhd_of_chart hD hG hf ho hR hW
      refine ⟨_, h1, ?_, ?_, isBluntSpearNbhd_regType hD hf ho hR hW hO⟩
      · obtain ⟨w, φ, -, -, -, -, -, h5⟩ := h1.structure_eq hD
        show (openRay D _ (f ⟨vertex v, trivial⟩)).Nonempty
        rw [h5]
        exact ⟨_, symm_mem_pull φ (x := ⟨vertex (w + 1), vertex_mem_spear hR.le (by linarith)⟩) ⟨w + 1, by simp, rfl⟩⟩
      · intro h
        have h5 : (Sum.inl x : EAll a ⊕ Mod0) ∈ img f (spear v R) := by rw [h]; trivial
        obtain ⟨w, -, hw⟩ := h5
        cases hw

/-- The past half `{τ < 0}` of `𝔼₀`. -/
def pastHalf : Opens Mod0 := ⟨{x | (co x).1 < 0}, isOpen_lt (continuous_fst.comp co.continuous) continuous_const⟩

/-- **« Such neighborhoods may not exists, for instance if `M` is a past half `{τ < 0}` of `𝔼₀` »** (`BTZ_1.tex:630`): `{τ < 0}` is an
`𝔼_{≥0}`-manifold with BTZ points, and it has no spear neighbourhood, of any vertex and any radius. -/
theorem pastHalf_no_spearNbhd : IsSpacetime (openCausality (modelCausality none) pastHalf) ∧ (singType pastHalf 0).Nonempty ∧
    ∀ (Δ : Set pastHalf) (p : pastHalf) (R : ℝ) (U : Set pastHalf),
      ¬ IsSpearNbhd (openCausality (modelCausality none) pastHalf) Δ p R U := by
  have hM : IsSpacetime (openCausality (modelCausality none) pastHalf) :=
    isSpacetime_opens (isSpacetime_model none) pastHalf ((causallyArcConnected_model none).absolutelyMinimalOn_all pastHalf)
  haveI := hM.isEManifold.locallyConnectedSpace
  have hv : vertex (-1) ∈ pastHalf := by
    show (co (vertex (-1))).1 < 0
    rw [co_vertex]; norm_num
  have hS : (⟨_, hv⟩ : pastHalf) ∈ Sing 𝐆 𝐗 pastHalf := by
    rw [sing_opensSingular]; exact mem_sing_iff0.2 (by rw [co_vertex])
  obtain ⟨e', he', hs', h'⟩ := exists_isEChart (a := none) (M := pastHalf) (U := ⊤) (f := fun x => ((x : pastHalf) : Mod0))
    (pastHalf.isOpen.isOpenEmbedding_subtypeVal.comp (⊤ : Opens pastHalf).isOpen.isOpenEmbedding_subtypeVal)
    (haveI : LocallyConnectedSpace (⊤ : Opens pastHalf) :=
      (⊤ : Opens pastHalf).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
     IsAEMorphismOf.comp (isAEMorphism_opensSingular_val pastHalf) (isAEMorphism_opensSingular_val ⊤))
    (x := ⟨_, hv⟩) trivial
  have hall : ∀ y : pastHalf, y ∈ e'.source := fun y => by rw [hs']; trivial
  refine ⟨hM, ⟨_, hS, hasType_of_isEChart he' (hall _)⟩, fun Δ p R U h => ?_⟩
  obtain ⟨v, φ, hφ, -, hfr⟩ := h.iso
  obtain ⟨-, h2⟩ := (frontier_eq_iff h.pos φ).1 hfr
  obtain ⟨e, he, -, htar, -, -⟩ := exists_chart h.pos hφ h2
  obtain ⟨c, hc⟩ := axis_translation he he' (I := Ioi v) isPreconnected_Ioi
    (fun t ht => by rw [htar]; exact (vertex_mem_interior h.pos).2 ht) fun t _ => hall _
  set t := max (v + 1) (-c) with ht
  have h3 := hc t (lt_of_lt_of_le (lt_add_one v) (le_max_left _ _))
  have h4 : (e' (e.symm (t, 0))).1 < 0 := by
    have h5 := h' ⟨e.symm (t, 0), trivial⟩
    rw [show e' (e.symm (t, 0)) = _ from h5]
    exact (e.symm (t, 0)).2
  rw [h3] at h4
  have h6 : t + c < 0 := h4
  linarith [le_max_right (v + 1) (-c)]

end Instances

end EGeZeroSpears
end GX
