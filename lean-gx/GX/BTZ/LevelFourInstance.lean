import GX.BTZ.CuspFillCauchy
import GX.BTZ.EGeZeroRegMax
import GX.BTZ.HolonomyPrintedCor
import Mathlib.NumberTheory.Modular
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# A Cauchy-compact `𝔼₀`-manifold with BTZ lines: `Γ∖I⁺(0)`, `Γ` of level 4, with its six cusps filled

Target `T-btz-cauchy-compact-instance` (`roadmap/roadmap.toml`), step 7 of `campaign/T-btz-headline-repr/PLAN.md`, § 2. `papers/btz/legacy/labeled/BTZ_1.tex`.
**0 `sorry`**, standard axioms. No row is marked: `btzprop:surjective` (l.1250) is for every admissible `ρ`; this is one manifold.

> a `𝔼`-manifold is called Cauchy-compact […] if there exists a smooth spacelike Cauchy-surface `Σ` in `M` which is compact (l.227)
>
> The marked representation `ρ_L : Γ → SO₀(1, 2)` is thus the holonomy of a unique marked finite volume complete hyperbolic surface with exactly `s` cusps (l.1159)

It is the first Cauchy-compact manifold with a BTZ line in the library. `Γ = Causal.Flat.gamma4 0`, the image in `SO₀(1, 2)` of the matrices of `SL₂(ℤ)` that are `1`
modulo 4; `CCAction Γ ℋ` is strict (`Causal.Flat.ccAction_gamma4`), and `B = Γ∖D(ℋ)`, `D(ℋ) = I⁺(0)` (`GX.DomainQuotient.domOpens_hyperboloid`).

## Main declarations

* `exists_level_four_filling`: `B`, a tube for each of the six cusps (`GX.CuspFill.CuspFamily`), and a filling `M`: globally hyperbolic, connected, an `𝔼₀`-manifold,
  `reg(M) = B`, the `j`-th BTZ line the axis of the `j`-th tube, exactly six of them, Cauchy-compact in the strong sense (`GX.SmoothCauchy.IsSmoothCauchyCompact`).
  `exists_level_four_cauchyCompact`: the same without the construction.
* `exists_level_four_maximal`: a Cauchy-maximal one, with the same properties and `π₁(reg(M))` not metabelian; in the proof it is the maximal Cauchy extension of the first.
* `exists_level_four_conclusions`: the hypotheses of `btzprop:abs_max` (l.1078), `btzcor:abs_max` (l.1083), `btzprop:cauchy_abs_max` (l.1048) and `btzcor:common_reg` (l.1274)
  hold for one manifold at once, with `reg(M) ≠ M`; hypotheses and conclusions are written out, « maximal » with the corrected targets of DEC-364, DEC-368.
* `exists_singLineEquiv`: a Cauchy extension of an `𝔼_{≥0}`-manifold has its singular lines, prolonged, and no other. `isSmoothCauchyCompact_of_isCauchyEmb`: it is
  Cauchy-compact in the strong sense if the manifold, connected, is.
* `exists_six_cusps`, `exists_compact_rest`: the cusps of `Γ`, with `r₀ = 1`, and a compact `K ⊆ ℋ` such that `ℋ` is the union of the translates of `K` and of the six cusp
  parts of radius `1/2`.

**The proof.** In the coordinates `(A, B, C)`, `AB = 1 + C²`, `B > 0`, of `ℋ` a matrix `(a b; c d)` sends `B` to `c²A + 2cdC + d²B`, so `B(x)B(hx) ≥ c²`
(`sq_le_of_isInt`). Hence the parts `{B < 1}` of `ℋ` at the images of the null vector `u₀` by `g`, `g' ∈ SL₂(ℤ)` are disjoint, and disjoint from their translates, when the first
columns of `g` and `g'` are not equal up to sign modulo 4: `4 ∤ a'c − c'a`. There are six such classes (`cuspMat`). Conversely each point of `ℋ` has an image under
`SL₂(ℤ)` with `3B² ≤ 4` and `2|C| ≤ B`, by the fundamental domain of mathlib (`ModularGroup.exists_smul_mem_fd`, with `z = (C + i)/B`); the `24` products
`g_i (1 k; 0 1)`, `i < 6`, `k < 4`, are up to sign all the inverses modulo 4 (`exists_class`, by `decide`), so a product of one of them with this matrix is in `Γ`; the image has
`B ≥ 1/2`, and is in a compact set, or `B < 1/2`, and is in the `i`-th cusp part. Then `GX.CuspFillCauchy.exists_fill_cauchyCompact`.

The extension: each singular line of `N` is an inextensible causal curve, so it meets once the Cauchy surface that comes from `M`.

## Hypothesis checklist

| the title | here |
|---|---|
| « Cauchy-compact » (l.227) | ✓ strong form (DEC-365 (b)): the surface is compact, `C^∞` at its BTZ points too, space-like at the regular ones |
| « with a BTZ line » | ✓ `Fin 6 ≃ GX.HolonomyPrinted.SingLine M`: the connected components of `sing(M)`, all of type `0` |
| « its six cusps » | ✓ there is no other: `exists_compact_rest`; it is what makes the surface compact |
| globally hyperbolic | ✓ causal, with compact diamonds (DEC-358) |
| « `Γ∖I⁺(0)` […] filled » | ✓ `IsQuotientOf B Γ D(ℋ)` and a `GX.CuspFill.Filling`, in `exists_level_four_filling` |

## SCOPE (disclosed)

* **No marking.** `(g, s) = (0, 6)` by hand; no `GX.HolonomyPrinted.Marking` of `reg(M)` is given: it asks for free generators of `Γ`, and that the circles of the tubes go to
  them. So this is not an instance of all the hypotheses of l.1153. One is `GX.SurjConstruct.exists_level_two`, for `GX.BTZAdm.LevelTwo.rep`, `(g, s) = (0, 3)`.
* The holonomy is linear: the tangent vector at this point of Teichmüller space is `0`.
* The statement of `exists_level_four_maximal` has the properties only: not that it extends the manifold of `exists_level_four_filling`, nor that it is a filling of the cusps of a
  larger flat manifold.
* In `exists_level_four_filling` it is not said which tube is at which cusp of `Γ`: for that, `GX.CuspFillCauchy.exists_fill_cauchyCompact` with `exists_six_cusps`.
* `btzcor:common_reg` is for two manifolds `M`, `N`; here `N = M`.
* No massive particle: `reg_{>0}(M) = reg(M)`. For massive ones see `GX.EGeZeroRegMax.exists_instance`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real Pointwise ContDiff

namespace LevelFour

open EGeZeroBridge IsomFamily SingSubmanifold CuspFillCauchy

/-! ## 1. Isometries given by integer matrices; the six cusps -/

section Group

open CuspTube hiding co
open Causal.Flat (linOf graph hyperboloid minkB)
open DomainQuotient (IsQuotProj domOpens)
open Causal.Flat (gamma4 upperIsom sl2Lin IsCong4 cong4Lin sl2Lin_comp isom_ext_smul)

/-- `⟨x, x⟩`. -/
local notation "𝐐" => Causal.Flat.minkQ

/-- The hyperboloid, `{⟨x, x⟩ = −1}`, the future half. -/
local notation "ℋ" => (graph (hyperboloid 2) : Set (Causal.Minkowski 2))

/-- `g` acts as an integer matrix of determinant `1`. -/
def IsInt (g : Causal.Flat.isom 2) (a b c d : ℤ) : Prop := a * d - b * c = 1 ∧ ∀ x : Causal.Minkowski 2, g • x = sl2Lin (n := 0) a b c d x

theorem IsInt.mul {g g' : Causal.Flat.isom 2} {a b c d a' b' c' d' : ℤ} (h : IsInt g a b c d) (h' : IsInt g' a' b' c' d') :
    IsInt (g * g') (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  refine ⟨by linear_combination (a' * d' - b' * c') * h.1 + h'.1, fun x => ?_⟩
  rw [mul_smul, h'.2, h.2, ← LinearMap.comp_apply, sl2Lin_comp]; push_cast; rfl

theorem IsInt.inv {g : Causal.Flat.isom 2} {a b c d : ℤ} (h : IsInt g a b c d) : IsInt g⁻¹ d (-b) (-c) a := by
  refine ⟨by linear_combination h.1, fun x => ?_⟩
  have hr : (a : ℝ) * d - b * c = 1 := by exact_mod_cast h.1
  rw [inv_smul_eq_iff, h.2, ← LinearMap.comp_apply, sl2Lin_comp]
  push_cast
  rw [show (a : ℝ) * d + b * -c = 1 by linarith, show (a : ℝ) * -b + b * a = 0 by ring, show (c : ℝ) * d + d * -c = 0 by ring,
    show (c : ℝ) * -b + d * a = 1 by linarith, Causal.Flat.sl2Lin_one]; rfl

theorem isInt_of_mem {γ : Causal.Flat.isom 2} (h : γ ∈ gamma4 0) : ∃ a b c d : ℤ, IsInt γ (1 + 4 * a) (4 * b) (4 * c) (1 + 4 * d) := by
  obtain ⟨a, b, c, d, h1, h2⟩ := h
  exact ⟨a, b, c, d, h1, fun x => by rw [h2, cong4Lin]; push_cast; rfl⟩

/-- The level 4 group is normal in `SL₂(ℤ)`. -/
theorem conj_mem {g γ : Causal.Flat.isom 2} {a b c d : ℤ} (h : IsInt g a b c d) (hγ : γ ∈ gamma4 0) : g * γ * g⁻¹ ∈ gamma4 0 := by
  obtain ⟨a', b', c', d', h'⟩ := isInt_of_mem hγ
  obtain ⟨h2, h3⟩ := (h.mul h').mul h.inv
  have hdet := h.1
  have key : ∀ {P Q R T P' Q' R' T' : ℤ}, P = 1 + 4 * P' → Q = 4 * Q' → R = 4 * R' → T = 1 + 4 * T' → P * T - Q * R = 1 →
      (∀ x : Causal.Minkowski 2, (g * γ * g⁻¹) • x = sl2Lin (n := 0) P Q R T x) → g * γ * g⁻¹ ∈ gamma4 0 := by
    rintro P Q R T P' Q' R' T' rfl rfl rfl rfl h4 h5
    exact ⟨P', Q', R', T', h4, fun x => by rw [h5, cong4Lin]; push_cast; rfl⟩
  exact key (P' := a * a' * d + b * c' * d - a * b' * c - b * d' * c) (Q' := -a * a' * b - b * c' * b + a * b' * a + b * d' * a)
    (R' := c * a' * d + d * c' * d - c * b' * c - d * d' * c) (T' := -c * a' * b - d * c' * b + c * b' * a + d * d' * a)
    (by linear_combination hdet) (by ring) (by ring) (by linear_combination hdet) h2 h3

/-- An isometry takes a cusp to a cusp. -/
theorem isCusp_conj {Γ Γ' : Subgroup (Causal.Flat.isom 2)} {S S' : Set (Causal.Minkowski 2)} {p u : Causal.Minkowski 2} {κ r₀ : ℝ}
    {c : Causal.Flat.isom 2} (h : IsCusp Γ S p u κ r₀ c) (g : Causal.Flat.isom 2) (hS : g • S ⊆ S') (h1 : g * c * g⁻¹ ∈ Γ')
    (h2 : ∀ γ ∈ Γ', g⁻¹ * γ * g ∈ Γ) : IsCusp Γ' S' (g • p) (linOf g u) κ r₀ (g * c * g⁻¹) where
  null := (null_linOf g h.null h.fst_pos).1
  fst_pos := (null_linOf g h.null h.fst_pos).2
  κ_pos := h.κ_pos
  r₀_pos := h.r₀_pos
  subset := by rw [← smul_cuspPart]; exact (smul_set_mono h.subset).trans hS
  mem := h1
  smul_p := by rw [mul_smul, mul_smul, inv_smul_smul, h.smul_p]
  lin_u := by
    show linOf g (linOf c (linOf g⁻¹ (linOf g u))) = linOf g u
    rw [Causal.Flat.linOf_inv_apply_linOf, h.lin_u]
  ne_one := fun h0 => h.ne_one (by rwa [mul_inv_eq_one, mul_eq_left] at h0)
  stab := by
    rintro γ hγ ⟨_, ⟨z, hz, rfl⟩, hz'⟩
    have hz' : γ • z ∈ cuspPart (g • p) (linOf g u) κ r₀ := hz'
    obtain ⟨x, rfl⟩ : ∃ x, z = g • x := ⟨g⁻¹ • z, by rw [smul_inv_smul]⟩
    rw [mem_cuspPart_smul_iff] at hz
    have h3 : (g⁻¹ * γ * g) • x ∈ cuspPart p u κ r₀ := by
      rw [← mem_cuspPart_smul_iff g, mul_smul, mul_smul, smul_inv_smul]; exact hz'
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h.stab _ (h2 γ hγ) ⟨_, ⟨_, hz, rfl⟩, h3⟩)
    refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
    rw [conj_zpow, hk]; group

/-- `r(x) r(hx) ≥ c²` on `ℋ`. -/
theorem sq_le_of_isInt {h : Causal.Flat.isom 2} {a b c d : ℤ} (hh : IsInt h a b c d) {x : Causal.Minkowski 2} (hx : 𝐐 x = -1) :
    (c : ℝ) ^ 2 ≤ hgt 0 u₀ x * hgt 0 u₀ (h • x) := by
  obtain ⟨⟨A, B, C⟩, rfl⟩ := nullToMink.surjective x
  have hh' : ∀ y : ℝ × ℝ × ℝ, hgt 0 u₀ (nullToMink y) = y.2.1 := fun y => by rw [hgt, sub_zero, u₀, minkB_nullToMink]; simp only; ring
  rw [minkQ_nullToMink, nullQ] at hx
  rw [hh.2, sl2Lin_nullToMink, hh', hh']
  simp only at hx ⊢
  have : B * ((c : ℝ) ^ 2 * A + 2 * c * d * C + (d : ℝ) ^ 2 * B) = (c : ℝ) ^ 2 + (c * C + d * B) ^ 2 := by
    linear_combination (-(c : ℝ) ^ 2) * hx
  rw [this]; nlinarith [sq_nonneg ((c : ℝ) * C + d * B)]

/-- **A cusp of the level 4 group, with `r₀ = 1`**, at the image of `u₀` by each `g` in `SL₂(ℤ)`. -/
theorem isCusp_level_four_int {g : Causal.Flat.isom 2} {a b c d : ℤ} (h : IsInt g a b c d) :
    IsCusp (gamma4 0) ℋ 0 (linOf g u₀) 1 1 (g * upperIsom (n := 0) 4 * g⁻¹) := by
  have h0 : g • (0 : Causal.Minkowski 2) = 0 := by rw [h.2, map_zero]
  have h1 := isCusp_conj (Γ' := gamma4 0) (S' := ℋ) (isCusp_level_four.mono one_pos (by norm_num)) g (Causal.Flat.smul_graph_hyperboloid h0).le
    (conj_mem h Causal.Flat.upperIsom_mem) fun γ hγ => by
      have := conj_mem h.inv hγ
      rwa [inv_inv] at this
  rwa [h0] at h1

/-- When the first columns are not equal up to sign modulo 4, `4 ∤ a'c − c'a`, the cusp parts are disjoint under `Γ`. -/
theorem disjoint_level_four_of_not_dvd {g g' γ : Causal.Flat.isom 2} {a b c d a' b' c' d' : ℤ} (h : IsInt g a b c d) (h' : IsInt g' a' b' c' d')
    (hn : ¬ (4 : ℤ) ∣ a' * c - c' * a) (hγ : γ ∈ gamma4 0) :
    Disjoint (γ • cuspPart 0 (linOf g u₀) 1 1) (cuspPart 0 (linOf g' u₀) 1 1) := by
  obtain ⟨p, q, r, s, h1⟩ := isInt_of_mem hγ
  have h2 := (h'.inv.mul h1).mul h
  have h00 : ∀ {k : Causal.Flat.isom 2} {a b c d : ℤ}, IsInt k a b c d → k • (0 : Causal.Minkowski 2) = 0 := fun h => by rw [h.2, map_zero]
  have hR : (-c' * (1 + 4 * p) + a' * (4 * r)) * a + (-c' * (4 * q) + a' * (1 + 4 * s)) * c ≠ 0 := fun h0 =>
    hn ⟨c' * p * a - a' * r * a + c' * q * c - a' * s * c, by linear_combination h0⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ hz'
  have hz' : γ • z ∈ cuspPart 0 (linOf g' u₀) 1 1 := hz'
  obtain ⟨x, rfl⟩ : ∃ x, z = g • x := ⟨g⁻¹ • z, by rw [smul_inv_smul]⟩
  have h3 : x ∈ cuspPart 0 u₀ 1 1 := by rw [← mem_cuspPart_smul_iff g, h00 h]; exact hz
  have h4 : (g'⁻¹ * γ * g) • x ∈ cuspPart 0 u₀ 1 1 := by
    rw [← mem_cuspPart_smul_iff g', h00 h', mul_smul, mul_smul, smul_inv_smul]; exact hz'
  have h5 := sq_le_of_isInt h2 (x := x) (by have := h3.2.2; rw [sub_zero] at this; rw [this]; norm_num)
  have h6 : ∀ {R : ℤ}, R ≠ 0 → (1 : ℝ) ≤ (R : ℝ) ^ 2 := fun {R} hR => by
    exact_mod_cast (show (1 : ℤ) ≤ R ^ 2 by have := Int.one_le_abs hR; rw [← sq_abs]; nlinarith)
  have h7 := mul_lt_mul'' h3.2.1 h4.2.1 h3.1.le h4.1.le
  linarith [h6 hR]

theorem isInt_upper (n : ℤ) : IsInt (upperIsom (n := 0) n) 1 n 0 1 := ⟨by ring, fun x => by rw [Causal.Flat.upperIsom_smul]; push_cast; rfl⟩

theorem isInt_lower (n : ℤ) : IsInt (Causal.Flat.lowerIsom (n := 0) n) 1 0 n 1 := ⟨by ring, fun x => by rw [Causal.Flat.lowerIsom_smul]; push_cast; rfl⟩

/-- The matrices of the six cusps. -/
def cuspMat (i : Fin 6) : ℤ × ℤ × ℤ × ℤ := (![(1, 0, 0, 1), (0, -1, 1, 1), (1, 0, 1, 1), (1, 0, 2, 1), (1, 0, 3, 1), (2, 1, 1, 1)] : Fin 6 → ℤ × ℤ × ℤ × ℤ) i

/-- **The six cusps of level 4 at once**, `r₀ = 1` for each, with their matrices. -/
theorem exists_six_cusps : ∃ g : Fin 6 → Causal.Flat.isom 2,
    (∀ i, IsInt (g i) (cuspMat i).1 (cuspMat i).2.1 (cuspMat i).2.2.1 (cuspMat i).2.2.2) ∧
    (∀ i, IsCusp (gamma4 0) ℋ 0 (linOf (g i) u₀) 1 1 (g i * upperIsom (n := 0) 4 * (g i)⁻¹)) ∧
      Pairwise fun i k => ∀ γ ∈ gamma4 0, Disjoint (γ • cuspPart 0 (linOf (g i) u₀) 1 1) (cuspPart 0 (linOf (g k) u₀) 1 1) := by
  have key : ∀ i : Fin 6, ∃ g : Causal.Flat.isom 2, IsInt g (cuspMat i).1 (cuspMat i).2.1 (cuspMat i).2.2.1 (cuspMat i).2.2.2 := by
    intro v
    fin_cases v
    · exact ⟨_, isInt_lower 0⟩
    · exact ⟨_, (isInt_upper (-1)).mul (isInt_lower 1)⟩
    · exact ⟨_, isInt_lower 1⟩
    · exact ⟨_, isInt_lower 2⟩
    · exact ⟨_, isInt_lower 3⟩
    · exact ⟨_, (isInt_upper 1).mul (isInt_lower 1)⟩
  choose g hg using key
  refine ⟨g, hg, fun i => isCusp_level_four_int (hg i), fun i k hik γ hγ => disjoint_level_four_of_not_dvd (hg i) (hg k) ?_ hγ⟩
  revert i k
  decide

/-! ## 2. The compact rest -/

open ModularGroup UpperHalfPlane in
/-- Each integer matrix of determinant `1` is given by an isometry. -/
theorem exists_isInt (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ∃ g : Causal.Flat.isom 2, IsInt g (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  have h : M ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction h using Subgroup.closure_induction with
  | one => exact ⟨1, by simp, fun x => by simp [Causal.Flat.sl2Lin_one]⟩
  | mem g hg =>
    simp only [mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · refine ⟨upperIsom (n := 0) (-1 : ℤ) * Causal.Flat.lowerIsom (n := 0) (1 : ℤ) * upperIsom (n := 0) (-1 : ℤ), ?_⟩
      · have := ((isInt_upper (-1)).mul (isInt_lower 1)).mul (isInt_upper (-1))
        convert this using 1 <;> simp [ModularGroup.S]
    · exact ⟨_, by simpa [ModularGroup.T] using isInt_upper 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g, hg⟩ := hx
    obtain ⟨h, hh⟩ := hy
    refine ⟨g * h, ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact hg.mul hh
  | inv x _ hx =>
    obtain ⟨g, hg⟩ := hx
    refine ⟨g⁻¹, ?_⟩
    have := hg.inv
    simpa [Matrix.SpecialLinearGroup.SL2_inv_expl] using this

/-- The coordinates of a point of `ℋ`. -/
theorem mem_hyp {A B C : ℝ} : nullToMink (A, B, C) ∈ ℋ ↔ A * B = 1 + C ^ 2 ∧ 0 < B := by
  rw [Causal.Flat.graph_hyperboloid]
  show 𝐐 (nullToMink (A, B, C)) = -1 ∧ 0 < (nullToMink (A, B, C)).1 ↔ _
  rw [minkQ_nullToMink, fst_nullToMink, nullQ]
  simp only [nullτ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : A * B = 1 + C ^ 2 := by linarith
    refine ⟨h3, ?_⟩
    by_contra h4
    nlinarith [sq_nonneg C, sq_nonneg A, sq_nonneg B]
  · rintro ⟨h1, h2⟩
    have : 0 < A := by by_contra h; nlinarith [sq_nonneg C]
    exact ⟨by linarith, by linarith⟩

open UpperHalfPlane in
/-- **Reduction** (`ModularGroup.exists_smul_mem_fd`): each point of `ℋ` has an image `(A, B, C)` under `SL₂(ℤ)` with `3B² ≤ 4`, `2|C| ≤ B`. -/
theorem exists_reduced {x : Causal.Minkowski 2} (hx : x ∈ ℋ) : ∃ (h : Causal.Flat.isom 2) (a b c d : ℤ), IsInt h a b c d ∧
    ∃ A B C : ℝ, h • x = nullToMink (A, B, C) ∧ 3 * B ^ 2 ≤ 4 ∧ 2 * |C| ≤ B := by
  obtain ⟨⟨A, B, C⟩, rfl⟩ := nullToMink.surjective x
  obtain ⟨h1, h2⟩ := mem_hyp.1 hx
  let z : ℍ := ⟨⟨C / B, 1 / B⟩, by show 0 < 1 / B; positivity⟩
  obtain ⟨M, hM1, hM2⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨h, hh⟩ := exists_isInt M
  refine ⟨h, _, _, _, _, hh, ?_⟩
  have hdet : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast hh.1
  rw [hh.2, sl2Lin_nullToMink]
  refine ⟨_, _, _, rfl, ?_⟩
  set a : ℝ := ((M 0 0 : ℤ) : ℝ)
  set b : ℝ := ((M 0 1 : ℤ) : ℝ)
  set c : ℝ := ((M 1 0 : ℤ) : ℝ)
  set d : ℝ := ((M 1 1 : ℤ) : ℝ)
  set B' := c ^ 2 * A + 2 * c * d * C + d ^ 2 * B with hB'
  set C' := a * c * A + (a * d + b * c) * C + b * d * B with hC'
  have h3 : B * B' = c ^ 2 + (c * C + d * B) ^ 2 := by rw [hB']; linear_combination c ^ 2 * h1
  have h3' : B * C' = a * c + (a * C + b * B) * (c * C + d * B) := by rw [hC']; linear_combination a * c * h1
  have hB'0 : 0 < B' := by
    have h4 : 0 < c ^ 2 + (c * C + d * B) ^ 2 := by
      rcases eq_or_ne c 0 with h5 | h5
      · have : d ≠ 0 := fun h6 => by rw [h5, h6] at hdet; simp at hdet
        rw [h5]; have : d * B ≠ 0 := mul_ne_zero this h2.ne'
        simp only [zero_mul, zero_add]; positivity
      · positivity
    rw [← h3] at h4; exact (pos_iff_pos_of_mul_pos h4).1 h2
  have hz : ((M • z : ℍ) : ℂ) = ⟨C' / B', 1 / B'⟩ := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    have hne : ((c : ℂ) * (z : ℂ) + (d : ℂ)) ≠ 0 := by
      have := UpperHalfPlane.linear_ne_zero (cd := ![c, d]) z (fun h => ?_)
      · simpa using this
      · have h5 := congrFun h 0; have h6 := congrFun h 1
        simp at h5 h6; rw [h5, h6] at hdet; simp at hdet
    show ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) = _
    rw [div_eq_iff hne]
    have hzc : (z : ℂ) = ⟨C / B, 1 / B⟩ := rfl
    rw [hzc]
    have hB0 := h2.ne'
    have hB'0 := hB'0.ne'
    have e1 : B' * (a * C + b * B) = C' * (c * C + d * B) - c := by
      refine mul_left_cancel₀ hB0 ?_
      linear_combination (a * C + b * B) * h3 - (c * C + d * B) * h3' - c * B * hdet
    have e2 : a * B' = C' * c + (c * C + d * B) := by
      refine mul_left_cancel₀ hB0 ?_
      linear_combination a * h3 - c * h3' + (c * C + d * B) * B * hdet
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      field_simp
      linarith
    · simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      field_simp
      linarith
  have h5 : |C' / B'| ≤ 1 / 2 := by have : (M • z : ℍ).re = C' / B' := congrArg Complex.re hz
                                    rwa [← this]
  have h6 : 1 ≤ (C' / B') * (C' / B') + (1 / B') * (1 / B') := by
    have := hM1; rw [hz, Complex.normSq_apply] at this; exact this
  rw [abs_div, abs_of_pos hB'0, div_le_iff₀ hB'0] at h5
  have h7 : B' ^ 2 ≤ C' ^ 2 + 1 := by
    have : (C' / B') * (C' / B') + (1 / B') * (1 / B') = (C' ^ 2 + 1) / B' ^ 2 := by field_simp
    rwa [this, le_div_iff₀ (by positivity), one_mul] at h6
  have h8 : C' ^ 2 ≤ (1 / 2 * B') ^ 2 := by rw [← sq_abs C']; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  exact ⟨by nlinarith, by linarith⟩

/-- **The compact piece of the reduced points**, `1/2 ≤ B ≤ 2`, `|C| ≤ 1`. -/
def redPart : Set (Causal.Minkowski 2) := nullToMink '' ((Icc (0 : ℝ) 4 ×ˢ Icc (1 / 2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1) ∩ {y | y.1 * y.2.1 = 1 + y.2.2 ^ 2})

theorem isCompact_redPart : IsCompact redPart :=
  ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right (isClosed_eq (by fun_prop) (by fun_prop))).image nullToMinkHomeomorph.continuous

theorem redPart_subset : redPart ⊆ ℋ := by
  rintro _ ⟨⟨A, B, C⟩, ⟨⟨-, h2, -⟩, h4⟩, rfl⟩
  exact mem_hyp.2 ⟨h4, by have := h2.1; simp only at this; linarith⟩

/-- **The classes modulo 4**: each matrix of determinant `1` is, up to sign, the inverse of one of the `g_i (1 k; 0 1)`, `i < 6`, `k < 4`. -/
theorem exists_class (a b c d : ZMod 4) (h : a * d - b * c = 1) : ∃ (i : Fin 6) (k : Fin 4) (s : Bool),
    let σ : ZMod 4 := if s then 1 else -1
    let P : ZMod 4 := (cuspMat i).1
    let Q : ZMod 4 := (cuspMat i).1 * (k : ℕ) + (cuspMat i).2.1
    let R : ZMod 4 := (cuspMat i).2.2.1
    let T : ZMod 4 := (cuspMat i).2.2.1 * (k : ℕ) + (cuspMat i).2.2.2
    P * a + Q * c = σ ∧ P * b + Q * d = 0 ∧ R * a + T * c = 0 ∧ R * b + T * d = σ := by
  revert a b c d
  decide +kernel

theorem mem_gamma4_of_cong {γ : Causal.Flat.isom 2} {a b c d : ℤ} (h : IsInt γ a b c d) {s : Bool}
    (h1 : (a : ZMod 4) = if s then 1 else -1) (h2 : (b : ZMod 4) = 0) (h3 : (c : ZMod 4) = 0) (h4 : (d : ZMod 4) = if s then 1 else -1) : γ ∈ gamma4 0 := by
  obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 4).1 h2
  obtain ⟨r, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c 4).1 h3
  obtain ⟨hdet, hx⟩ := h
  cases s
  · obtain ⟨p, hp⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + 1) 4).1 (by push_cast; rw [h1]; decide)
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d + 1) 4).1 (by push_cast; rw [h4]; decide)
    obtain rfl : a = 4 * p - 1 := by push_cast at hp; linarith
    obtain rfl : d = 4 * t - 1 := by push_cast at ht; linarith
    refine ⟨-p, -q, -r, -t, by unfold IsCong4; push_cast at hdet; linear_combination hdet, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := nullToMink.surjective x
    rw [hx, cong4Lin, sl2Lin_nullToMink, sl2Lin_nullToMink]
    congr 1; push_cast
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  · obtain ⟨p, hp⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) 4).1 (by push_cast; rw [h1]; decide)
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 1) 4).1 (by push_cast; rw [h4]; decide)
    obtain rfl : a = 1 + 4 * p := by push_cast at hp; linarith
    obtain rfl : d = 1 + 4 * t := by push_cast at ht; linarith
    exact ⟨p, q, r, t, by unfold IsCong4; push_cast at hdet; linear_combination hdet, fun x => by rw [hx, cong4Lin]; push_cast; rfl⟩

/-- **The level 4 group has no other cusp than the six**: `ℋ` is the union of the translates of a compact part `K` and of the six cusp parts of radius `1/2`. -/
theorem exists_compact_rest {g : Fin 6 → Causal.Flat.isom 2} (hg : ∀ i, IsInt (g i) (cuspMat i).1 (cuspMat i).2.1 (cuspMat i).2.2.1 (cuspMat i).2.2.2) :
    ∃ K : Set (Causal.Minkowski 2), K ⊆ ℋ ∧ IsCompact K ∧ ∀ x ∈ ℋ, ∃ γ ∈ gamma4 0, γ • x ∈ K ∨ ∃ i, γ • x ∈ cuspPart 0 (linOf (g i) u₀) 1 (1 / 2) := by
  have h00 : ∀ {k : Causal.Flat.isom 2} {a b c d : ℤ}, IsInt k a b c d → k • (0 : Causal.Minkowski 2) = 0 := fun h => by rw [h.2, map_zero]
  let w : Fin 6 × Fin 4 → Causal.Flat.isom 2 := fun ik => g ik.1 * upperIsom (n := 0) (((ik.2 : ℕ) : ℤ) : ℝ)
  have hw : ∀ ik, IsInt (w ik) _ _ _ _ := fun ik => (hg ik.1).mul (isInt_upper ((ik.2 : ℕ) : ℤ))
  have hℋ : ∀ {k : Causal.Flat.isom 2}, k • (0 : Causal.Minkowski 2) = 0 → ∀ {y}, y ∈ ℋ → k • y ∈ ℋ := fun h0 _ hy =>
    (Causal.Flat.smul_graph_hyperboloid h0).le (smul_mem_smul_set hy)
  refine ⟨⋃ ik, w ik • redPart, iUnion_subset fun ik => ?_, isCompact_iUnion fun ik => isCompact_redPart.image (continuous_const_smul (w ik)), fun x hx => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hℋ (h00 (hw ik)) (redPart_subset hy)
  obtain ⟨h, a, b, c, d, hh, A, B, C, hy, h1, h2⟩ := exists_reduced hx
  have hyH : nullToMink (A, B, C) ∈ ℋ := hy ▸ hℋ (h00 hh) hx
  obtain ⟨h3, h4⟩ := mem_hyp.1 hyH
  obtain ⟨i, k, s, e1, e2, e3, e4⟩ := exists_class a b c d (by have := congrArg (Int.cast : ℤ → ZMod 4) hh.1; push_cast at this; exact this)
  refine ⟨w (i, k) * h, mem_gamma4_of_cong (s := s) ((hw (i, k)).mul hh) ?_ ?_ ?_ ?_, ?_⟩
  · rw [← e1]; push_cast; ring
  · rw [← e2]; push_cast; ring
  · rw [← e3]; push_cast; ring
  · rw [← e4]; push_cast; ring
  rw [mul_smul, hy]
  have hB2 : B ≤ 2 := by nlinarith
  rcases le_or_gt (1 / 2) B with hB | hB
  · refine Or.inl (mem_iUnion.2 ⟨(i, k), smul_mem_smul_set ⟨(A, B, C), ⟨⟨⟨?_, ?_⟩, ⟨hB, hB2⟩, abs_le.1 ?_⟩, h3⟩, rfl⟩⟩)
    · by_contra h5; nlinarith [sq_nonneg C]
    · have : C ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg C]
      show A ≤ 4
      nlinarith
    · linarith
  · refine Or.inr ⟨i, ?_⟩
    have h5 : upperIsom (n := 0) (((k : ℕ) : ℤ) : ℝ) • nullToMink (A, B, C) ∈ cuspPart 0 u₀ 1 (1 / 2) := by
      have h0 := h00 (isInt_upper ((k : ℕ) : ℤ))
      have hq : 𝐐 (upperIsom (n := 0) (((k : ℕ) : ℤ) : ℝ) • nullToMink (A, B, C)) = -1 := by have := hℋ h0 hyH; rw [Causal.Flat.graph_hyperboloid] at this; exact this.1
      have hh' : ∀ y : ℝ × ℝ × ℝ, hgt 0 u₀ (nullToMink y) = y.2.1 := fun y => by rw [hgt, sub_zero, u₀, minkB_nullToMink]; simp only; ring
      have h6 : hgt 0 u₀ (upperIsom (n := 0) (((k : ℕ) : ℤ) : ℝ) • nullToMink (A, B, C)) = B := by
        rw [(isInt_upper _).2, sl2Lin_nullToMink, hh']; push_cast; ring
      exact ⟨by rw [h6]; exact h4, by rw [h6]; exact hB, by rw [sub_zero, hq]; norm_num⟩
    have := (mem_cuspPart_smul_iff (g i)).2 h5
    rwa [h00 (hg i), ← mul_smul] at this

/-- **The level 4 group is not metabelian**: for `a = (1 4; 0 1)`, `b = (1 0; 4 1)`, `[a, b]` and `[a, b⁻¹]` do not commute. -/
theorem gamma4_not_isMetabelianGroup : ¬ IsMetabelianGroup (gamma4 0) := fun h => by
  obtain ⟨a, ha⟩ : ∃ a : Causal.Flat.isom 2, IsInt a 1 4 0 1 := ⟨_, isInt_upper 4⟩
  obtain ⟨b, hb⟩ : ∃ b : Causal.Flat.isom 2, IsInt b 1 0 4 1 := ⟨_, isInt_lower 4⟩
  have h1 : a ∈ gamma4 0 := mem_gamma4_of_cong ha (s := true) (by decide) (by decide) (by decide) (by decide)
  have h2 : b ∈ gamma4 0 := mem_gamma4_of_cong hb (s := true) (by decide) (by decide) (by decide) (by decide)
  have h3 : a * b * a⁻¹ * b⁻¹ * (a * b⁻¹ * a⁻¹ * b) = a * b⁻¹ * a⁻¹ * b * (a * b * a⁻¹ * b⁻¹) := by
    have h3 := congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.1 (h ⟨a, h1⟩ ⟨b, h2⟩ ⟨a, h1⟩ ⟨b, h2⟩⁻¹))
    simpa only [commutatorElement_def, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv] using h3
  have h4 := ((ha.mul hb).mul ha.inv).mul hb.inv
  have h5 := ((ha.mul hb.inv).mul ha.inv).mul hb
  -- the entries under the diagonal are `14464` and `18560`
  have h6 := (h4.mul h5).2 (nullToMink (1, 0, 0))
  rw [h3, (h5.mul h4).2, sl2Lin_nullToMink, sl2Lin_nullToMink] at h6
  have h7 := congrArg (fun y : ℝ × ℝ × ℝ => y.2.1) (nullToMink.injective h6)
  norm_num at h7

end Group

/-! ## 3. The Cauchy-compact manifold -/

section Manifold

open CuspTube hiding co
open Causal.Flat (graph hyperboloid gamma4)
open DomainQuotient (IsQuotProj domOpens)
open CuspFill (CuspFamily Filling)

/-- `ℋ`. -/
local notation "ℋ" => (graph (hyperboloid 2) : Set (Causal.Minkowski 2))

/-- **A Cauchy-compact `𝔼₀`-manifold with BTZ lines, with its construction**: `B = Γ∖I⁺(0)`, `Γ` of level 4 (`D(ℋ) = I⁺(0)`,
`GX.DomainQuotient.domOpens_hyperboloid`), `𝒯` six disjoint tubes, in the proof one for each cusp, and `M` the filling. In the proof all the hypotheses of
`exists_fill_cauchyCompact` hold at once. -/
theorem exists_level_four_filling : ∃ (B : Causal.Flat.FlatSpacetime.{0} 2) (pr : domOpens ℋ → B), Causal.Flat.IsQuotientOf B (gamma4 0) (domOpens ℋ) ∧
    IsQuotProj (gamma4 0) pr ∧
    letI := CuspFill.flatStr B
    ∃ (𝒯 : CuspFamily B (Fin 6)) (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure (Causal.Flat.isom 2) (Causal.Minkowski 2) M)
      (D : Causal.Causality M) (E : Filling 𝒯 M), IsSpacetime D ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold M {0} ∧ ConnectedSpace M ∧
        range E.incl = Reg (Causal.Flat.isom 2) (Causal.Minkowski 2) M ∧ (∃ L : Fin 6 ≃ HolonomyPrinted.SingLine M, ∀ j, (L j).1 = E.line j) ∧
          SmoothCauchy.IsSmoothCauchyCompact D := by
  obtain ⟨g, hg, h1, h2⟩ := exists_six_cusps
  obtain ⟨K, hK, hKc, hcov⟩ := exists_compact_rest hg
  have h : Causal.Flat.CCAction (gamma4 0) ℋ := Causal.Flat.ccAction_gamma4
  obtain ⟨B, hB⟩ := DomainQuotient.exists_quotient_dependenceDomain h
  obtain ⟨pr, hπ⟩ := DomainQuotient.exists_isQuotProj hB
  obtain ⟨-, -, 𝒯, -, ⟨M, i1, i2, D, E, h3, h4, h5, hr, h6, hL⟩, h7⟩ := exists_fill_cauchyCompact h hπ (fun x hx => eqAt_hyperboloid ⊤ hx) h1 h2
  exact ⟨B, pr, hB, hπ, 𝒯, M, i1, i2, D, E, h3, h4, h5, h6, hr, hL, (h7 M D E h3).2 K (fun _ => 1 / 2) hK hKc (fun _ => by norm_num) hcov⟩

/-- **A connected, globally hyperbolic, Cauchy-compact `𝔼₀`-manifold with exactly six BTZ lines**: `Γ∖I⁺(0)`, `Γ` of level 4, with its six cusps filled. -/
theorem exists_level_four_cauchyCompact : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure (Causal.Flat.isom 2) (Causal.Minkowski 2) M)
    (D : Causal.Causality M), IsSpacetime D ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold M {0} ∧ ConnectedSpace M ∧
      Nonempty (Fin 6 ≃ HolonomyPrinted.SingLine M) ∧ SmoothCauchy.IsSmoothCauchyCompact D := by
  obtain ⟨B, pr, -, -, 𝒯, M, i1, i2, D, E, h3, h4, h5, h6, -, ⟨L, -⟩, h7⟩ := exists_level_four_filling
  exact ⟨M, i1, i2, D, h3, h4, h5, h6, ⟨L⟩, h7⟩

end Manifold

/-! ## 4. A Cauchy extension: its singular lines, its compact Cauchy surfaces -/

section CauchyExtension

open E0Class HolonomyPrinted

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

variable {M N : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {C : Causal.Causality M}
  {D : Causal.Causality N} {φ : M → N}

/-- Each singular line meets each Cauchy surface, once. -/
theorem existsUnique_mem_singLine (hC : IsSpacetime C) {S : Set M} (hS : C.IsCauchySurface S) {p : M} (hp : p ∈ Sing 𝐆 𝐗 M) :
    ∃! x, x ∈ connectedComponentIn (Sing 𝐆 𝐗 M) p ∩ S := by
  obtain ⟨γ, -, -, h1, h2⟩ := EGeZeroCausality.exists_line hC hp
  have h3 := hS _ _ h1
  rwa [image_univ, h2] at h3

/-- **A Cauchy extension has the singular lines of `M`**, each prolonged, and no other: `Δ ↦` the line that contains `φ(Δ)` is a bijection. `M`, `N` are
`𝔼_{≥0}`-manifolds, connected or not. -/
theorem exists_singLineEquiv (hC : IsSpacetime C) (hD : IsSpacetime D) (h : IsCauchyEmb C D φ) :
    ∃ L : SingLine M ≃ SingLine N, ∀ Δ, φ '' Δ.1 ⊆ (L Δ).1 := by
  obtain ⟨S, hS, hS'⟩ := h.exists_cauchy
  have hsing : ∀ x, φ x ∈ Sing 𝐆 𝐗 N ↔ x ∈ Sing 𝐆 𝐗 M := fun x => Set.ext_iff.1 (h.isAEMorphism.preimage_reg_sing h.isOpenEmbedding.isLocalHomeomorph).2 x
  have hsub : ∀ p ∈ Sing 𝐆 𝐗 M, φ '' connectedComponentIn (Sing 𝐆 𝐗 M) p ⊆ connectedComponentIn (Sing 𝐆 𝐗 N) (φ p) := fun p hp =>
    (isPreconnected_connectedComponentIn.image φ h.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
      ⟨p, mem_connectedComponentIn hp, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (hsing x).2 (connectedComponentIn_subset _ _ hx))
  let f : SingLine M → SingLine N := fun Δ => ⟨connectedComponentIn (Sing 𝐆 𝐗 N) (φ Δ.2.choose), _, (hsing _).2 Δ.2.choose_spec.1, rfl⟩
  have hf : ∀ Δ, φ '' Δ.1 ⊆ (f Δ).1 := fun Δ => by
    have h1 := hsub _ Δ.2.choose_spec.1
    rwa [← Δ.2.choose_spec.2] at h1
  have hmeet : ∀ Δ : SingLine M, ∃ x ∈ Δ.1, x ∈ S := by
    rintro ⟨_, p, hp, rfl⟩
    obtain ⟨x, hx, -⟩ := existsUnique_mem_singLine hC hS hp
    exact ⟨x, hx.1, hx.2⟩
  have heq : ∀ (Δ : SingLine M) (x), x ∈ Δ.1 → Δ.1 = connectedComponentIn (Sing 𝐆 𝐗 M) x := by
    rintro ⟨_, p, hp, rfl⟩ x hx; exact connectedComponentIn_eq hx
  refine ⟨Equiv.ofBijective f ⟨fun Δ₁ Δ₂ h12 => ?_, ?_⟩, hf⟩
  · obtain ⟨x₁, h1, h1'⟩ := hmeet Δ₁
    obtain ⟨x₂, h2, h2'⟩ := hmeet Δ₂
    have h3 : x₁ = x₂ := h.isOpenEmbedding.injective ((existsUnique_mem_singLine hD hS' ((hsing _).2 Δ₁.2.choose_spec.1)).unique
      ⟨hf Δ₁ ⟨x₁, h1, rfl⟩, x₁, h1', rfl⟩ ⟨(h12 ▸ hf Δ₂ ⟨x₂, h2, rfl⟩ : φ x₂ ∈ (f Δ₁).1), x₂, h2', rfl⟩)
    exact Subtype.ext ((heq Δ₁ x₁ h1).trans (h3 ▸ (heq Δ₂ x₂ h2).symm))
  · rintro ⟨_, q, hq, rfl⟩
    obtain ⟨_, ⟨hx, x, -, rfl⟩, -⟩ := existsUnique_mem_singLine hD hS' hq
    have h1 : x ∈ Sing 𝐆 𝐗 M := (hsing x).1 (connectedComponentIn_subset _ _ hx)
    let Δ : SingLine M := ⟨_, x, h1, rfl⟩
    have h2 : φ x ∈ (f Δ).1 := hf Δ ⟨x, mem_connectedComponentIn h1, rfl⟩
    exact ⟨Δ, Subtype.ext ((connectedComponentIn_eq h2).trans (connectedComponentIn_eq hx).symm)⟩

/-- **A Cauchy extension of a connected Cauchy-compact manifold is Cauchy-compact**, in the strong sense, by the image of the same surface. -/
theorem isSmoothCauchyCompact_of_isCauchyEmb [ConnectedSpace M] (hC : IsSpacetime C) (hD : IsSpacetime D) (h : IsCauchyEmb C D φ)
    (hc : SmoothCauchy.IsSmoothCauchyCompact C) : SmoothCauchy.IsSmoothCauchyCompact D := by
  haveI := h.connectedSpace hD
  obtain ⟨S, hS, hS1, hSc⟩ := hc
  refine ⟨φ '' S, ⟨EGeZeroAbsMax.isCauchySurface_image hC hD h.1 h.2 h.3 h.4.injective hS.cauchy hSc, ?_⟩, ?_, hSc.image h.4.continuous⟩
  · rintro _ ⟨x, hx, rfl⟩ hr
    refine AbsMaxPrinted.isSpacelikeAt_map (n := ⊤) le_top h.3 h.4 ?_
    rw [preimage_image_eq _ h.4.injective]
    exact hS.spacelike x hx ((Set.ext_iff.1 (h.3.preimage_reg_sing h.4.isLocalHomeomorph).1 x).1 hr)
  · rintro _ ⟨x, hx, rfl⟩
    exact EGeZeroCaps.isSurfaceAt_map (n := ⊤) le_top hD.isEManifold h.3 h.4 (hS1 x hx)

end CauchyExtension

/-! ## 5. The Cauchy-maximal manifold -/

section Maximal

open E0Class HolonomyPrinted Causal.Flat
open DomainQuotient (IsQuotProj domOpens)
open EGeZeroCausality (regType)
open EGeZeroExtensions.CommonReg (regO)

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] causalStr

/-- `B` is `reg(M)`, as a space. -/
theorem exists_regHomeo {B : Type} [TopologicalSpace B] [SingularGXStructure 𝐆 𝐗 B] {ι : Type} {𝒯 : CuspFill.CuspFamily B ι} {M : Type} [TopologicalSpace M]
    [SingularGXStructure 𝐆 𝐗 M] (E : CuspFill.Filling 𝒯 M) (h : range E.incl = Reg 𝐆 𝐗 M) : ∃ f : B ≃ₜ regOpens M, ∀ b, (f b : M) = E.incl b :=
  ⟨E.isBTZEmbedding.1.toHomeomorph.trans (Homeomorph.setCongr (by rw [h]; rfl)), fun _ => rfl⟩

/-- `π₁(Γ∖D(ℋ))` is not metabelian: its holonomy is onto `Γ`. -/
theorem quotient_not_isMetabelianGroup {B : FlatSpacetime.{0} 2} (hB : IsQuotientOf B (gamma4 0) (domOpens (graph (hyperboloid 2)))) (b : B) :
    ¬ IsMetabelianGroup (FundamentalGroup B b) := by
  obtain ⟨-, ρ, -, -, -, -, -, h, -⟩ := DomainQuotient.exists_devPair (ccAction_gamma4 (n := 0)) hB b
  have h1 : ¬ IsMetabelianGroup ρ.range := by rw [h]; exact gamma4_not_isMetabelianGroup
  haveI := locPathConnectedSpace_of_flat 2 B
  exact BTZAdm.not_isMetabelianGroup_of_surjective _ (Causal.UniversalCover.deckHom_surjective (semilocallySimplyConnected_of_flat 2 B))
    (BTZAdm.not_isMetabelianGroup_of_surjective _ ρ.rangeRestrict_surjective h1)

/-- **A Cauchy-maximal, Cauchy-compact `𝔼₀`-manifold with BTZ lines**, in the proof the maximal Cauchy extension of the manifold of `exists_level_four_filling`. It is
connected, globally hyperbolic, with a compact smooth space-like Cauchy surface, smooth on the BTZ lines too, and exactly six BTZ lines; `π₁(reg(M))` is not
metabelian. -/
theorem exists_level_four_maximal : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), IsSpacetime C ∧
    C.GloballyHyperbolic ∧ BTZType.IsEManifold M {0} ∧ ConnectedSpace M ∧ Nonempty (Fin 6 ≃ SingLine M) ∧ SmoothCauchy.IsSmoothCauchyCompact C ∧
      IsCauchyMaximal C {0} ∧ ∀ x₀ : regOpens M, ¬ IsMetabelianGroup (FundamentalGroup (regOpens M) x₀) := by
  obtain ⟨B, pr, hB, hπ, 𝒯, N, _, _, D, E, hD, hG, hA, hNc, hr, ⟨L, -⟩, hK⟩ := exists_level_four_filling
  obtain ⟨M, _, s, C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hD) hG
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb D C φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hD hC).2 h2
  have hMA := hφ.isEManifold hC hA
  haveI := hφ.connectedSpace hC
  haveI := hC.t2
  obtain ⟨L', -⟩ := exists_singLineEquiv hD hC hφ
  refine ⟨M, _, _, C, hC, hφ.2, hMA, inferInstance, ⟨L.trans L'⟩, isSmoothCauchyCompact_of_isCauchyEmb hD hC hφ hK,
    (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hMA).2 h3, fun x₀ => ?_⟩
  -- the `π₁` of `Γ∖D(ℋ)`, of `reg(N)`, of `reg(M)`
  letI := CuspFill.flatStr B
  haveI := hNc
  obtain ⟨f, -⟩ := exists_regHomeo E hr
  obtain ⟨y⟩ : Nonempty (regOpens N) := inferInstance
  have e1 : Injective (FundamentalGroup.map (f : C(B, regOpens N)) (f.symm y)) := map_injective_of_homotopy (f : C(B, regOpens N)) (f.symm : C(regOpens N, B))
    (H := fun q => q.2) continuous_snd (fun _ => rfl) (fun a => (f.symm_apply_apply a).symm) _
  have e2 := BTZAdm.not_isMetabelianGroup_of_injective _ (injective_map_regIncl hD hC hφ _)
    (BTZAdm.not_isMetabelianGroup_of_injective _ e1 (quotient_not_isMetabelianGroup hB _))
  haveI : LocPathConnectedSpace (regOpens M) := locPathConnectedSpace_of_flat 2 (regFlat M)
  haveI : PathConnectedSpace (regOpens M) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact BTZAdm.not_isMetabelianGroup_of_injective (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ x₀).toMonoidHom
    (MulEquiv.injective _) e2

/-- **The hypotheses hold together with BTZ lines** in `btzprop:abs_max` (l.1078), `btzcor:abs_max` (l.1083), `btzprop:cauchy_abs_max` (l.1048) and
`btzcor:common_reg` (l.1274, with `N = M`): one connected globally hyperbolic `𝔼₀`-manifold `M`, Cauchy-compact, Cauchy-maximal, with six BTZ lines, `reg(M) ≠ M`, and what
they say of it. `reg(M)` is globally hyperbolic, Cauchy-complete, absolutely maximal, and `𝔼_∅`-maximal; `M` is `𝔼₀`-maximal and BTZ-maximal; an automorphism of `reg(M)`
extends in one way to `M`. For `𝔼_A`-maximal the targets are connected (DEC-364). -/
theorem exists_level_four_conclusions : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), (IsSpacetime C ∧
    C.GloballyHyperbolic ∧ BTZType.IsEManifold M {0} ∧ ConnectedSpace M ∧ SmoothCauchy.IsSmoothCauchyCompact C ∧ IsCauchyMaximal C {0}) ∧
    Nonempty (Fin 6 ≃ SingLine M) ∧ (regOpens M : Set M) ≠ univ ∧
      ((openCausality C (regOpens M)).GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyComplete (openCausality C (regOpens M)) ∧
        AbsMaxPrinted.IsAbsolutelyMaximal (regOpens M)) ∧
      EGeZeroAbsMax.IsEAMaximal.{0, 0} (regOpens M) ({0} \ {0}) ∧
      EGeZeroAbsMax.IsEAMaximal.{0, 0} M {0} ∧ IsBTZMaximal.{0, 0} C ∧
      ∀ φ : regO M → regO M, IsAEMorphism 𝐆 𝐗 φ → Bijective φ →
        ∃! a : M ≃ₜ M, IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm ∧ ∀ x : regO M, a x = φ x := by
  obtain ⟨M, _, _, C, hC, hG, hA, hc, ⟨L⟩, hK, hm, -⟩ := exists_level_four_maximal
  have hK' : EGeZeroAbsMax.IsCauchyCompact C := hK.weak.weak
  have hO : (regOpens M : Set M) = regType M {β | 0 < β} := AbsMaxPrinted.coe_regOpens hC hA
  refine ⟨M, _, _, C, ⟨hC, hG, hA, hc, hK, hm⟩, ⟨L⟩, fun h => ?_, AbsMaxPrinted.abs_max_e0_printed hC hA hG hK.weak (mem_singleton 0) hm,
    ((EGeZeroRegMax.btzprop_abs_max.{0} hC hA hG hK hm hO).2.2.1.2 inferInstance).2, (EGeZeroAbsMax.btzprop_cauchy_abs_max hC hA hG hK').1 hm,
    EGeZeroAbsMax.isBTZMaximal_of_isCauchyMaximal hC hA hG hK' hm,
    fun φ hφ hb => EGeZeroExtensions.CommonReg.btzcor_common_reg hC hC hA hA hG hG hK' hK' hm hm hφ hb⟩
  obtain ⟨-, p, hp, -⟩ := L 0
  exact hp (h.symm.subset (mem_univ p))

end Maximal

end LevelFour

end GX
