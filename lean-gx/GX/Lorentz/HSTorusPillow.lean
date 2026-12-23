import GX.BBS.HSTorusSwap
import GX.BBS.GerochRegular

/-!
# The quotient of the regular HS-torus by its involution: a compact connected space `S = T/τ`, its singular HS-structure with exactly four singular points, and its closed causal curve

Research target `T-bbs-hcausal-pillow` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N61 § 6),
on the « in other words » that follows `` `bbsdef:Hcausal` `` (`colI_v1.tex` l.1120–1125). **No
label is marked**: the definition itself (l.1114–1118) and its statement of record, the
singular-line form (DEC-231 (e)), are not touched. 0 `sorry`, standard axioms only. The second half
(the four cone points, `S` is a singular HS-surface, the refutation) is
`GX.Lorentz.HSTorusPillowApex`.

> In other words, a singular HS-surface is causal if the following singularity types are excluded:
> - space-like or light-like singularities of degree $\geq 4$,
> - Misner singularities. (l.1120–1125)

## Main declarations (namespace `GX.TorusPillow`)

* **(1) The fixed points of `τ`** (`GX.TorusSwap.swap`, on `T = Ω/⟨B_ζ⟩`, `…Tor ζ`). `[σ]` is fixed
  iff `R_π σ = B_ζⁿ σ` for some `n` (`…mem_fixedSet_iff`); on `dS² ∪ ∂ℍ²±` this forces `X(σ) = 0`,
  which `Ω` excludes (`…minkQ_neg_of_mem_fixedSet`), and in every case `B_{nζ/2} σ = ± pole`:
  **`…fixedSet_eq`**, the fixed set is `[±pole]`, `[±B_{ζ/2} pole]` (`…conePtTor ζ b k`, `b` the
  sign, `k = 0, 1`), four distinct points (`…conePtTor_injective`, `…ncard_fixedSet`).
* **(2) `S`.** `{±1}` acts on `T` through `τ` (`…swapAction`); `…markedTorus hζ` is
  `GX.hsTorusQuotient hζ` with the fixed set declared singular
  (`GX.SingularChartStructure.declareSing`; DEC-226 (a)); `…isQuotientAction_pillow`; the space
  `…Pillow ζ` and its structure **`…pillow hζ`**, the quotient of record (DEC-281,
  `GX.SingularHSStructure.quotient`). `S` is compact, Hausdorff, connected (`…compactSpace_pillow`,
  `…t2Space_pillow`, `…connectedSpace_pillow`, through `…isConnected_omega`), with singular set the
  four classes (**`…pillow_sing_eq`**, `…ncard_pillow_sing`). Off them `Ω → S` (`…cls`) reads as an
  element of `SO₀(1,2)` in some chart (`…exists_chart_cls`).
* **(4) The closed causal curve.** `D_I` embeds in `S` (`…injOn_DI`: `τ` moves it to `D_J`), so the
  loop `r ↦ [(e^{ζr}, 1, e^{ζr})]` (`…loop ζ`) is a closed causal curve of `S`, not constant
  (**`…isClosedCausalCurve_loop`**); `…hasCCC_pillow`, `…not_isCausal_pillow`.

## Hypothesis checklist

| the roadmap / N61 § 6 | here |
|---|---|
| `ζ > 0` | ✓ every `ζ > 0`; the list of the fixed points holds for every `ζ`, their being distinct for `ζ > 0` |
| « `τ` has exactly four fixed points » | ✓ `fixedSet_eq`, `ncard_fixedSet` (no other one on `dS²` or on the photons) |
| `sing := F`, the atlas the restrictions of the charts to `Fᶜ`, the structure quotient | ✓ `markedTorus`, `pillow` |
| compact, Hausdorff | ✓, and connected |
| the image of `hsTorusLoopI`, over `D_I` where the projection is injective | ✓ `loop`, `injOn_DI` |
| « CCC » | ✓ `GX.SingularHSStructure.IsClosedCausalCurve` (future causal, `1`-periodic, not constant) |

## SCOPE (disclosed)

* **(a) The two-element group** is `ℤˣ = {±1}`, `−1` acting by `τ`; `Pillow ζ` is its orbit space.
* **(b) Not here.** `S ≃ₜ 𝕊²` (`GX.Lorentz.HSTorusPillowSphere`); the regions of `S` (one hyperbolic
  region of each sign and one de Sitter region, N61 § 6 [r]); that `S` is oriented (`l.949`; the
  strict `GX.IsSingularHSSurface` has no orientation field, though every chart change is in
  `SO₀(1,2)`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSTorusSwap`, `GX.BBS.GerochRegular` (`declareSing`); lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX.TorusPillow

open GX.TorusSwap

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The fixed points of the involution of the torus -/

section Fixed

variable {ζ : ℝ}

/-- The regular HS-torus `T = Ω/⟨B_ζ⟩`, the space of `GX.hsTorusQuotient`. -/
abbrev Tor (ζ : ℝ) : Type := Orbits (Multiplicative ℤ) (HSTorus ζ)

/-- **The fixed set `F` of the involution `τ`** (`GX.TorusSwap.swap`). -/
def fixedSet (ζ : ℝ) : Set (Tor ζ) := {x | swap x = x}

theorem isClosed_fixedSet (hζ : 0 < ζ) : IsClosed (fixedSet ζ) :=
  haveI := t2Space_hsTorusOrbits hζ
  isClosed_eq continuous_swap continuous_id

/-- Equality of classes in the torus, upstairs. -/
theorem torMk_eq_iff {σ τ : HSTorus ζ} :
    orbitMk (Multiplicative ℤ) σ = orbitMk (Multiplicative ℤ) τ ↔
      ∃ n : ℤ, τ.val = HS.boost (1 : Fin 2) (n * ζ) • σ.val := by
  constructor
  · intro h
    obtain ⟨γ, rfl⟩ := exists_smul_eq_of_orbitMk_eq h
    exact ⟨γ.toAdd, HSTorus.val_smul γ σ⟩
  · rintro ⟨n, hn⟩
    have : τ = Multiplicative.ofAdd n • σ := HSTorus.ext (by rw [HSTorus.val_smul]; exact hn)
    rw [this, orbitMk_smul]

/-- `[σ]` is fixed by `τ` iff `R_π σ = B_ζⁿ σ` for some `n`. -/
theorem mem_fixedSet_iff {σ : HSTorus ζ} :
    orbitMk (Multiplicative ℤ) σ ∈ fixedSet ζ ↔
      ∃ n : ℤ, rotPi • σ.val = HS.boost (1 : Fin 2) (n * ζ) • σ.val := by
  show swap (orbitMk (Multiplicative ℤ) σ) = orbitMk (Multiplicative ℤ) σ ↔ _
  rw [swap_orbitMk, eq_comm, torMk_eq_iff]
  rfl

/-- **A fixed class is time-like**: on `dS² ∪ ∂ℍ²±`, `R_π σ = B_a σ` forces `X(σ) = 0`, which
`Ω` excludes. (`…fixedSet_eq` does not use it: `B_{nζ/2} σ` is fixed by `R_π`, so it is `±pole`.) -/
theorem minkQ_neg_of_mem_fixedSet {σ : HSTorus ζ}
    (h : orbitMk (Multiplicative ℤ) σ ∈ fixedSet ζ) : Causal.Flat.minkQ (σ.val : 𝕄) < 0 := by
  by_contra hq
  have hc : σ.val ∈ HS.closedDS := not_lt.1 hq
  obtain ⟨n, hn⟩ := mem_fixedSet_iff.1 h
  obtain ⟨c, hc0, hX⟩ := hsTorusX_boost (n * ζ) hc
  rw [← hn, hsTorusX_rotPi_smul] at hX
  have h0 : (1 + c) * hsTorusX σ.val = 0 := by linear_combination -hX
  exact (mem_hsTorusOmega_iff_of_mem_closedDS hc).1 σ.val_mem
    ((mul_eq_zero.1 h0).resolve_left (by linarith))

/-- The pole, or its antipode. -/
def polePt (b : Bool) : HS 2 := bif b then HS.pole 2 else -HS.pole 2

theorem polePt_mem (b : Bool) : polePt b ∈ HS.piece 2 (hypPiece b) := by
  cases b
  · exact HS.neg_mem_hypMinus_iff.2 HS.pole_mem_hypPlus
  · exact HS.pole_mem_hypPlus

theorem rotPi_smul_polePt (b : Bool) : rotPi • polePt b = polePt b := by
  cases b
  · show rotPi • (-HS.pole 2) = -HS.pole 2
    rw [hs_smul_neg, rotPi_smul_pole]
  · exact rotPi_smul_pole

theorem hsTorusF_polePt (b : Bool) : hsTorusF (polePt b) = 0 := by
  cases b
  · exact hsTorusF_neg_pole
  · exact hsTorusF_pole

/-- The fixed points of `R_π` on `HS²` are `±pole`. -/
theorem eq_polePt_of_rotPi {y : HS 2} (h : rotPi • y = y) : ∃ b, y = polePt b := by
  have h1 : (rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) (y : 𝕄) = y := by rw [← coe_rotPi_smul, h]
  rw [rotPi_apply] at h1
  have h2 : (y : 𝕄).2 = 0 := by
    have : -(y : 𝕄).2 = (y : 𝕄).2 := congrArg Prod.snd h1
    have h' : (2 : ℝ) • (y : 𝕄).2 = 0 := by
      rw [two_smul]; nth_rewrite 1 [← this]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h').resolve_left two_ne_zero
  have hm := HS.max_abs_fst_norm_snd y
  rw [h2, norm_zero, max_eq_left (abs_nonneg _)] at hm
  rcases (abs_eq zero_le_one).1 hm with h3 | h3
  · exact ⟨true, Subtype.ext (Prod.ext h3 h2)⟩
  · refine ⟨false, Subtype.ext ?_⟩
    show (y : 𝕄) = ((-HS.pole 2 : HS 2) : 𝕄)
    rw [coe_neg_hs]
    refine Prod.ext h3 ?_
    show (y : 𝕄).2 = -0
    rw [h2, neg_zero]

theorem polePt_mem_omega (b : Bool) : polePt b ∈ hsTorusOmega :=
  mem_hsTorusOmega_of_minkQ_neg (minkQ_lt_zero_of_mem_hypPiece (polePt_mem b))

variable (ζ) in
/-- `B_{kζ/2} (±pole)`, upstairs. -/
def conePtUp (b : Bool) (k : ℤ) : HSTorus ζ :=
  HSTorus.mk ζ (HS.boost (1 : Fin 2) (k * (ζ / 2)) • polePt b)
    (boost_one_smul_mem_hsTorusOmega _ (polePt_mem_omega b))

theorem conePtUp_val (b : Bool) (k : ℤ) :
    (conePtUp ζ b k).val = HS.boost (1 : Fin 2) (k * (ζ / 2)) • polePt b := rfl

variable (ζ) in
/-- **The class of `B_{kζ/2} (±pole)`** in the torus. -/
def conePtTor (b : Bool) (k : ℤ) : Tor ζ := orbitMk (Multiplicative ℤ) (conePtUp ζ b k)

theorem boost_smul_boost_smul (a c : ℝ) (y : HS 2) :
    HS.boost (1 : Fin 2) a • HS.boost (1 : Fin 2) c • y = HS.boost (1 : Fin 2) (a + c) • y := by
  rw [boost_one_add, mul_smul]

theorem conePtTor_mem (b : Bool) (k : ℤ) : conePtTor ζ b k ∈ fixedSet ζ := by
  refine mem_fixedSet_iff.2 ⟨-k, ?_⟩
  rw [conePtUp_val, rotPi_smul_boost_smul, rotPi_smul_polePt, boost_smul_boost_smul]
  congr 2
  push_cast; ring

theorem conePtTor_add_two_mul (b : Bool) (k m : ℤ) :
    conePtTor ζ b (k + 2 * m) = conePtTor ζ b k := by
  refine (torMk_eq_iff.2 ⟨m, ?_⟩).symm
  rw [conePtUp_val, conePtUp_val, boost_smul_boost_smul]
  congr 2
  push_cast; ring

theorem conePtUp_logF (b : Bool) (k : ℤ) : hsTorusF (conePtUp ζ b k).val = k * ζ := by
  rw [conePtUp_val, hsTorusF_boost _ (polePt_mem_omega b), hsTorusF_polePt]; ring

/-- **The four classes are distinct.** -/
theorem conePtTor_injective (hζ : 0 < ζ) {b b' : Bool} {k k' : ℤ} (hk : k = 0 ∨ k = 1)
    (hk' : k' = 0 ∨ k' = 1) (h : conePtTor ζ b k = conePtTor ζ b' k') : b = b' ∧ k = k' := by
  obtain ⟨n, hn⟩ := torMk_eq_iff.1 h
  constructor
  · have h1 : HS.region (polePt b') = HS.region (polePt b) := by
      have := congrArg HS.region hn
      rwa [conePtUp_val, conePtUp_val, HS.region_smul, HS.region_smul, HS.region_smul] at this
    rw [HS.region_eq_of_mem (polePt_mem b'), HS.region_eq_of_mem (polePt_mem b)] at h1
    revert h1
    cases b <;> cases b' <;> decide
  · have hF := congrArg hsTorusF hn
    rw [hsTorusF_boost _ (HSTorus.val_mem _), conePtUp_logF, conePtUp_logF] at hF
    have h2 : ((k' - k - 2 * n : ℤ) : ℝ) * ζ = 0 := by push_cast; linarith
    have h3 : k' - k - 2 * n = 0 := by exact_mod_cast (mul_eq_zero.1 h2).resolve_right hζ.ne'
    omega

/-- **(1) `τ` has exactly the four fixed points** `[±pole]`, `[±B_{ζ/2} pole]`. -/
theorem fixedSet_eq (ζ : ℝ) : fixedSet ζ =
    {conePtTor ζ true 0, conePtTor ζ true 1, conePtTor ζ false 0, conePtTor ζ false 1} := by
  ext x
  constructor
  · intro hx
    induction x using Quotient.inductionOn with
    | h σ =>
    obtain ⟨n, hn⟩ := mem_fixedSet_iff.1 hx
    set y : HS 2 := HS.boost (1 : Fin 2) (n * (ζ / 2)) • σ.val with hy
    have hry : rotPi • y = y := by
      rw [hy, rotPi_smul_boost_smul, hn, boost_smul_boost_smul]
      congr 2; ring
    obtain ⟨b, hb⟩ := eq_polePt_of_rotPi hry
    have hσ : orbitMk (Multiplicative ℤ) σ = conePtTor ζ b (-n) := by
      refine congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext ?_)
      rw [conePtUp_val, ← hb, hy, boost_smul_boost_smul]
      rw [show ((-n : ℤ) : ℝ) * (ζ / 2) + n * (ζ / 2) = 0 by push_cast; ring, boost_one_zero,
        one_smul]
    have h2 : conePtTor ζ b (-n) = conePtTor ζ b 0 ∨ conePtTor ζ b (-n) = conePtTor ζ b 1 := by
      rcases Int.even_or_odd' (-n) with ⟨m, hm | hm⟩
      · left; rw [hm, ← zero_add (2 * m), conePtTor_add_two_mul]
      · right; rw [hm, add_comm, conePtTor_add_two_mul]
    show orbitMk (Multiplicative ℤ) σ ∈ _
    rw [hσ]
    cases b <;> rcases h2 with h2 | h2 <;> rw [h2] <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact conePtTor_mem _ _

theorem ncard_fixedSet (hζ : 0 < ζ) : (fixedSet ζ).ncard = 4 := by
  have hne : ∀ {b b' : Bool} {k k' : ℤ}, (k = 0 ∨ k = 1) → (k' = 0 ∨ k' = 1) →
      ¬ (b = b' ∧ k = k') → conePtTor ζ b k ≠ conePtTor ζ b' k' := fun hk hk' h he =>
    h (conePtTor_injective hζ hk hk' he)
  rw [fixedSet_eq, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
  · exact hne (by simp) (by simp) (by simp)
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hne (by simp) (by simp) (by simp), hne (by simp) (by simp) (by simp)⟩
  · simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hne (by simp) (by simp) (by simp), hne (by simp) (by simp) (by simp),
      hne (by simp) (by simp) (by simp)⟩

end Fixed

/-! ## 2. The quotient `S = T/τ`, singular at the four fixed classes -/

section Pillow

variable {ζ : ℝ}

/-- **`{±1}` acting on the torus**, `−1` by the involution `τ`. -/
instance swapAction : MulAction ℤˣ (Tor ζ) where
  smul u x := if u = 1 then x else swap x
  one_smul _ := if_pos rfl
  mul_smul u v x := by
    show (if u * v = 1 then x else swap x) =
      if u = 1 then (if v = 1 then x else swap x) else swap (if v = 1 then x else swap x)
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [swap_swap]

theorem neg_one_smul_tor (x : Tor ζ) : (-1 : ℤˣ) • x = swap x := if_neg (by decide)

instance : ContinuousConstSMul ℤˣ (Tor ζ) := ⟨fun u => by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [one_smul]; exact continuous_id
  · simp only [neg_one_smul_tor]; exact TorusSwap.continuous_swap⟩

/-- **The torus with the four fixed classes declared singular** (allowed by DEC-226 (a)): the
charts of `GX.hsTorusQuotient`, restricted to the complement of `F`
(`GX.SingularChartStructure.declareSing`). -/
def markedTorus (hζ : 0 < ζ) : SingularHSStructure (Tor ζ) :=
  SingularHSStructure.ofChart
    ((hsTorusQuotient hζ).toChart.declareSing (isClosed_fixedSet hζ))

theorem markedTorus_sing (hζ : 0 < ζ) : (markedTorus hζ).sing = fixedSet ζ := by
  show (hsTorusQuotient hζ).sing ∪ fixedSet ζ = _
  rw [hsTorusQuotient_sing, empty_union]

/-- The charts of the marked torus. -/
theorem mem_markedTorus_atlas {hζ : 0 < ζ} {e : OpenPartialHomeomorph (Tor ζ) (HS 2)}
    (he : e ∈ (markedTorus hζ).atlas) : ∃ e₀ ∈ (hsTorusQuotient hζ).atlas,
      (e : Tor ζ → HS 2) = e₀ ∧ e.source = e₀.source ∩ (fixedSet ζ)ᶜ := by
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact ⟨e₀, he₀, rfl, OpenPartialHomeomorph.restrOpen_source _ _ _⟩

theorem exists_markedTorus_chart (hζ : 0 < ζ) {e₀ : OpenPartialHomeomorph (Tor ζ) (HS 2)}
    (he₀ : e₀ ∈ (hsTorusQuotient hζ).atlas) : ∃ e ∈ (markedTorus hζ).atlas,
      (e : Tor ζ → HS 2) = e₀ ∧ e.source = e₀.source ∩ (fixedSet ζ)ᶜ :=
  ⟨_, ⟨e₀, he₀, rfl⟩, rfl, OpenPartialHomeomorph.restrOpen_source _ _ _⟩

theorem swap_mem_fixedSet_iff {x : Tor ζ} : swap x ∈ fixedSet ζ ↔ x ∈ fixedSet ζ := by
  show swap (swap x) = swap x ↔ swap x = x
  rw [swap_swap, eq_comm]

/-- **The hypotheses of the quotient** (DEC-281) hold for `{1, τ}` on the marked torus: `τ` is an
HS-automorphism, free off the four singular points. -/
theorem isQuotientAction_pillow (hζ : 0 < ζ) : (markedTorus hζ).IsQuotientAction ℤˣ := by
  haveI := t2Space_hsTorusOrbits hζ
  refine ⟨fun u => ⟨fun x _ => ?_, fun x _ _ e he hxe e' he' hxe' => ?_⟩, fun x => ?_,
    fun x hx u hu => ?_⟩
  · show u • x ∈ (markedTorus hζ).sing ↔ x ∈ (markedTorus hζ).sing
    rw [markedTorus_sing]
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [one_smul]
    · rw [neg_one_smul_tor, swap_mem_fixedSet_iff]
  · obtain ⟨e₀, he₀, h1, h2⟩ := mem_markedTorus_atlas he
    obtain ⟨e₀', he₀', h1', h2'⟩ := mem_markedTorus_atlas he'
    change u • x ∈ e'.source at hxe'
    change ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, e' (u • y) = g • e y
    rw [h2] at hxe
    rw [h2'] at hxe'
    rw [h1, h1']
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [one_smul] at hxe'
      obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid
        ((hsTorusQuotient hζ).compatible e₀ he₀ e₀' he₀') hxe.1 hxe'.1
      exact ⟨g, hg.mono fun y hy => by rw [one_smul, hy]⟩
    · rw [neg_one_smul_tor] at hxe'
      obtain ⟨g, hg⟩ := (isIso_swapIso hζ).2 x trivial (by simp) e₀ he₀ hxe.1 e₀' he₀' hxe'.1
      exact ⟨g, hg.mono fun y hy => by rw [neg_one_smul_tor]; exact hy⟩
  · by_cases hx : swap x = x
    · refine ⟨univ, univ_mem, fun u _ => ?_⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact one_smul _ _
      · rw [neg_one_smul_tor, hx]
    · obtain ⟨V, W, hV, hW, hVW⟩ := t2_separation_nhds hx
      refine ⟨W ∩ swap ⁻¹' V, inter_mem hW (continuous_swap.continuousAt.preimage_mem_nhds hV),
        fun u hu => ?_⟩
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact one_smul _ _
      · obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hu
        simp only [neg_one_smul_tor] at hz'
        exact absurd hz'.1 (Set.disjoint_left.1 hVW hz.2)
  · rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · rw [neg_one_smul_tor] at hu
      change x ∉ (markedTorus hζ).sing at hx
      rw [markedTorus_sing] at hx
      exact absurd hu hx

/-- **The space `S = T/τ`**: the orbits of `{1, τ}` on the torus. -/
abbrev Pillow (ζ : ℝ) : Type := Orbits ℤˣ (Tor ζ)

/-- **(2) The singular HS-structure of `S`**, the quotient of record (DEC-281) of the marked
torus. -/
def pillow (hζ : 0 < ζ) : SingularHSStructure (Pillow ζ) :=
  (markedTorus hζ).quotient ℤˣ (isQuotientAction_pillow hζ)

/-- The projection `Ω → S`. -/
def cls (σ : HSTorus ζ) : Pillow ζ := orbitMk ℤˣ (orbitMk (Multiplicative ℤ) σ)

theorem continuous_cls : Continuous (cls : HSTorus ζ → Pillow ζ) :=
  continuous_quot_mk.comp continuous_quot_mk

theorem isOpenMap_cls : IsOpenMap (cls : HSTorus ζ → Pillow ζ) :=
  (isOpenMap_quotient_mk'_mul (Γ := ℤˣ) (T := Tor ζ)).comp
    (isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ))

theorem orbitMk_units_eq_iff {x y : Tor ζ} :
    orbitMk ℤˣ x = orbitMk ℤˣ y ↔ y = x ∨ y = swap x := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := exists_smul_eq_of_orbitMk_eq h
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl (one_smul _ _)
    · exact Or.inr (neg_one_smul_tor _)
  · rintro (rfl | rfl)
    · rfl
    · rw [← neg_one_smul_tor, orbitMk_smul]

/-- **Equality in `S`, upstairs**: the orbits of the infinite dihedral group `⟨B_ζ, R_π⟩`. -/
theorem cls_eq_iff {σ τ : HSTorus ζ} : cls σ = cls τ ↔
    (∃ n : ℤ, τ.val = HS.boost (1 : Fin 2) (n * ζ) • σ.val) ∨
      ∃ n : ℤ, τ.val = HS.boost (1 : Fin 2) (n * ζ) • rotPi • σ.val := by
  rw [cls, cls, orbitMk_units_eq_iff, swap_orbitMk, eq_comm, torMk_eq_iff,
    eq_comm (a := orbitMk _ τ), torMk_eq_iff]
  rfl

theorem pillow_sing (hζ : 0 < ζ) : (pillow hζ).sing = orbitMk ℤˣ '' fixedSet ζ := by
  rw [pillow, SingularHSStructure.quotient_sing, markedTorus_sing]

theorem cls_mem_sing_iff (hζ : 0 < ζ) (σ : HSTorus ζ) :
    cls σ ∈ (pillow hζ).sing ↔ orbitMk (Multiplicative ℤ) σ ∈ fixedSet ζ := by
  rw [← markedTorus_sing hζ]
  exact SingularChartStructure.orbitMk_mem_quotient_sing_iff (isQuotientAction_pillow hζ) _

variable (ζ) in
/-- **The singular points of `S`**: the classes of `B_{kζ/2} (±pole)`, `k = 0, 1`. -/
def conePt (b : Bool) (k : ℤ) : Pillow ζ := cls (conePtUp ζ b k)

/-- **The singular set of `S` is the four classes** `[±pole]`, `[±B_{ζ/2} pole]`. -/
theorem pillow_sing_eq (hζ : 0 < ζ) : (pillow hζ).sing =
    {conePt ζ true 0, conePt ζ true 1, conePt ζ false 0, conePt ζ false 1} := by
  rw [pillow_sing, fixedSet_eq]
  simp only [image_insert_eq, image_singleton]
  rfl

theorem ncard_pillow_sing (hζ : 0 < ζ) : (pillow hζ).sing.ncard = 4 := by
  rw [pillow_sing, Set.InjOn.ncard_image, ncard_fixedSet hζ]
  intro x hx y _ h
  rcases orbitMk_units_eq_iff.1 h with h | h
  · exact h.symm
  · rw [h]; exact (show swap x = x from hx).symm

theorem compactSpace_pillow (hζ : 0 < ζ) : CompactSpace (Pillow ζ) :=
  haveI := compactSpace_hsTorusOrbits hζ
  Quotient.compactSpace

theorem t2Space_pillow (hζ : 0 < ζ) : T2Space (Pillow ζ) := by
  haveI := compactSpace_hsTorusOrbits hζ
  haveI := t2Space_hsTorusOrbits hζ
  exact (IsProperlyDiscontinuous.of_properlyDiscontinuousSMul (Γ := ℤˣ) (M := Tor ζ)).t2Space

/-- **Off the four classes, `Ω → S` reads as an element of `SO₀(1,2)`** in some chart of `S`. -/
theorem exists_chart_cls (hζ : 0 < ζ) {σ : HSTorus ζ}
    (hσ : orbitMk (Multiplicative ℤ) σ ∉ fixedSet ζ) :
    ∃ e ∈ (pillow hζ).atlas, cls σ ∈ e.source ∧ ∃ g : Causal.Flat.lorentz 2,
      ∀ᶠ τ in 𝓝 σ, e (cls τ) = g • τ.val := by
  have hσ' : cls σ ∉ (pillow hζ).sing := fun h => hσ ((cls_mem_sing_iff hζ σ).1 h)
  obtain ⟨e, he, hse⟩ := (pillow hζ).exists_chart hσ'
  have hm : orbitMk (Multiplicative ℤ) σ ∉ (markedTorus hζ).sing := by rwa [markedTorus_sing]
  obtain ⟨ψ, hψs, hψ, hiso⟩ := SingularHSStructure.exists_isIso_quotient
    (isQuotientAction_pillow hζ) hm
  obtain ⟨ψ₀, hψ₀s, hψ₀, hiso₀⟩ := exists_isIso_hsTorusQuotient hζ σ
  obtain ⟨e₁, he₁, hse₁⟩ := (markedTorus hζ).exists_chart hm
  obtain ⟨e₀, he₀, h1, h2⟩ := mem_markedTorus_atlas he₁
  obtain ⟨g, hg⟩ := hiso.2 _ hψs hm e₁ he₁ hse₁ e he (by rw [hψ]; exact hse)
  obtain ⟨g₀, hg₀⟩ := hiso₀.2 σ hψ₀s (by simp) (hsTorusChart ζ σ) (hsTorusChart_mem ζ σ)
    (by rw [hsTorusChart_source]; trivial) e₀ he₀ (by rw [hψ₀]; rw [h2] at hse₁; exact hse₁.1)
  refine ⟨e, he, hse, g * g₀, ?_⟩
  have hcont : Continuous (orbitMk (Multiplicative ℤ) : HSTorus ζ → Tor ζ) := continuous_quot_mk
  filter_upwards [hcont.continuousAt.eventually hg, hg₀] with τ h h0
  rw [hψ, h1] at h
  rw [hψ₀, hsTorusChart_apply] at h0
  rw [mul_smul, ← h0]
  exact h

end Pillow

/-! ## 3. The closed causal curve of `S` -/

section Loop

variable {ζ : ℝ}

/-- **The loop of `S`**: `r ↦ [(e^{ζr}, 1, e^{ζr})]`, the image of `GX.hsTorusLoopI`. -/
def loop (ζ : ℝ) (r : ℝ) : Pillow ζ := orbitMk ℤˣ (hsTorusLoopI ζ r)

/-- The class of a de Sitter point is not fixed by `τ`. -/
theorem notMem_fixedSet_of_DI {x : Tor ζ} (hx : x ∈ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ) :
    x ∉ fixedSet ζ := by
  obtain ⟨σ, hσ, rfl⟩ := hx
  intro h
  exact absurd (show 0 < Causal.Flat.minkQ (σ.val : 𝕄) from hσ.1)
    (minkQ_neg_of_mem_fixedSet h).not_gt

/-- **`D_I` embeds in `S`**: `τ` moves it to `D_J`, disjoint from it. -/
theorem injOn_DI : InjOn (orbitMk ℤˣ : Tor ζ → Pillow ζ)
    (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ) := by
  intro x hx y hy h
  rcases orbitMk_units_eq_iff.1 h with h | h
  · exact h.symm
  · have hJ : swap x ∈ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ := by
      rw [← swap_image_DI]; exact mem_image_of_mem _ hx
    rw [← h] at hJ
    exact absurd hJ (Set.disjoint_left.1 disjoint_hsTorusDI_DJ hy)

/-- A future causal curve of the torus which avoids `F` is one of the marked torus. -/
theorem isFutureCausalCurve_marked (hζ : 0 < ζ) {γ : ℝ → Tor ζ}
    (hγ : (hsTorusQuotient hζ).IsFutureCausalCurve γ) (hF : ∀ r, γ r ∉ fixedSet ζ) :
    (markedTorus hζ).IsFutureCausalCurve γ := by
  refine ⟨hγ.1, fun s => ?_⟩
  obtain ⟨e₀, he₀, ε, hε, h⟩ := hγ.2 s
  obtain ⟨e, he, h1, h2⟩ := exists_markedTorus_chart hζ he₀
  refine ⟨e, he, ε, hε, fun s₁ hs₁ => ⟨by rw [h2]; exact ⟨(h s₁ hs₁).1, hF s₁⟩, ?_⟩⟩
  rw [h1]
  exact (h s₁ hs₁).2

/-- **(4) The loop is a closed causal curve of `S`** (HSCausal's definition: future causal,
`1`-periodic, not constant). -/
theorem isClosedCausalCurve_loop (hζ : 0 < ζ) : (pillow hζ).IsClosedCausalCurve (loop ζ) := by
  obtain ⟨h1, h2, s₁, s₂, hne⟩ := isClosedCausalCurve_hsTorusLoopI hζ
  refine ⟨(isFutureCausalCurve_marked hζ h1 fun r =>
      notMem_fixedSet_of_DI (hsTorusLoopI_mem r)).quotient (isQuotientAction_pillow hζ),
    fun r => congrArg (orbitMk ℤˣ) (h2 r), s₁, s₂, fun h => hne ?_⟩
  exact injOn_DI (hsTorusLoopI_mem s₁) (hsTorusLoopI_mem s₂) h

theorem hasCCC_pillow (hζ : 0 < ζ) : (pillow hζ).HasCCC := ⟨_, isClosedCausalCurve_loop hζ⟩

theorem not_isCausal_pillow (hζ : 0 < ζ) : ¬ (pillow hζ).IsCausal := fun h => h.2 (hasCCC_pillow hζ)

end Loop

/-! ## 4. `S` is connected -/

section Connected

variable {ζ : ℝ}

theorem exists_angle {X Y : ℝ} (h : X ^ 2 + Y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = X ∧ Real.sin θ = Y := by
  have h1 : -1 ≤ X := by nlinarith [sq_nonneg Y]
  have h2 : X ≤ 1 := by nlinarith [sq_nonneg Y]
  have h3 : 1 - X ^ 2 = Y ^ 2 := by linarith
  rcases le_total 0 Y with hY | hY
  · exact ⟨Real.arccos X, Real.cos_arccos h1 h2, by rw [Real.sin_arccos, h3, Real.sqrt_sq hY]⟩
  · refine ⟨-Real.arccos X, by rw [Real.cos_neg, Real.cos_arccos h1 h2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, h3, show Y ^ 2 = (-Y) ^ 2 by ring,
      Real.sqrt_sq (by linarith), neg_neg]

/-- The closed `1`-leaf over `(1, cos θ, sin θ)`. -/
theorem coe_hsTorusPhi {θ t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ((hsTorusPhi (θ, t) : HS 2) : 𝕄) = leafPt 1 (mink3 1 (Real.cos θ) (Real.sin θ)) t := by
  show leafPt 1 _ (projIcc (-1) 1 _ t : ℝ) = _
  rw [projIcc_of_mem _ ht]

theorem hsTorusPhi_mem_omega {θ t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hθ : Real.cos θ ≠ 0) :
    hsTorusPhi (θ, t) ∈ hsTorusOmega := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hu : (mink3 1 (Real.cos θ) (Real.sin θ)).2 0 ^ 2 +
      (mink3 1 (Real.cos θ) (Real.sin θ)).2 1 ^ 2 = 1 := by
    simp only [mink3_snd_zero, mink3_snd_one]; exact Real.cos_sq_add_sin_sq θ
  have hc : hsTorusPhi (θ, t) ∈ HS.closedDS := by
    show 0 ≤ Causal.Flat.minkQ ((hsTorusPhi (θ, t) : HS 2) : 𝕄)
    rw [coe_hsTorusPhi ht, minkQ_leafPt (one_pow 2) hu ht2]; linarith
  rw [mem_hsTorusOmega_iff_of_mem_closedDS hc, hsTorusX, coe_hsTorusPhi ht,
    nullDir_leafPt (one_pow 2) _ ht2]
  simpa using hθ

theorem hsTorusPhi_one (θ : ℝ) : hsTorusPhi (θ, 1) ∈ HS.piece 2 .bdPlus := by
  have h : ((hsTorusPhi (θ, 1) : HS 2) : 𝕄).1 = 1 := by
    rw [coe_hsTorusPhi ⟨by norm_num, le_rfl⟩]; rfl
  refine HS.mem_bdPlus_iff.2 ⟨h, ?_⟩
  have e : ‖((hsTorusPhi (θ, 1) : HS 2) : 𝕄).2‖ ^ 2 = 1 := by
    rw [norm_sq_snd_two, coe_hsTorusPhi ⟨by norm_num, le_rfl⟩]
    simp [leafPt]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e

theorem hsTorusPhi_neg_one (θ : ℝ) : hsTorusPhi (θ, -1) ∈ HS.piece 2 .bdMinus := by
  have h : ((hsTorusPhi (θ, -1) : HS 2) : 𝕄).1 = -1 := by
    rw [coe_hsTorusPhi ⟨le_rfl, by norm_num⟩]; rfl
  refine HS.mem_bdMinus_iff.2 ⟨h, ?_⟩
  have e : ‖((hsTorusPhi (θ, -1) : HS 2) : 𝕄).2‖ ^ 2 = 1 := by
    rw [norm_sq_snd_two, coe_hsTorusPhi ⟨le_rfl, by norm_num⟩]
    simp [leafPt]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e

/-- **`Ω` is connected**: the closed `1`-leaves in `Ω` join `closure ℍ²₊` to `closure ℍ²₋`. -/
theorem isConnected_omega : IsConnected (hsTorusOmega : Set (HS 2)) := by
  have hpole : HS.pole 2 ∈ hsTorusOmega := pole_mem_hsTorusOmega
  refine ⟨⟨_, hpole⟩, isPreconnected_of_forall (HS.pole 2) fun y hy => ?_⟩
  set A : Set (HS 2) := closure (HS.piece 2 .hypPlus) ∩ hsTorusOmega with hA
  set B : Set (HS 2) := closure (HS.piece 2 .hypMinus) ∩ hsTorusOmega with hB
  have hAc : IsPreconnected A := (hsTorus_isConnected_hypPiece true).isPreconnected.subset_closure
    (fun σ hσ => ⟨subset_closure hσ, mem_hsTorusOmega_of_minkQ_neg
      (minkQ_lt_zero_of_mem_hypPiece (b := true) hσ)⟩) inter_subset_left
  have hBc : IsPreconnected B := (hsTorus_isConnected_hypPiece false).isPreconnected.subset_closure
    (fun σ hσ => ⟨subset_closure hσ, mem_hsTorusOmega_of_minkQ_neg
      (minkQ_lt_zero_of_mem_hypPiece (b := false) hσ)⟩) inter_subset_left
  let K : ℝ → Set (HS 2) := fun θ => (fun t => hsTorusPhi (θ, t)) '' Icc (-1) 1
  have hKc : ∀ θ, IsPreconnected (K θ) := fun θ =>
    isPreconnected_Icc.image _
      (continuous_hsTorusPhi.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hKΩ : ∀ θ, Real.cos θ ≠ 0 → K θ ⊆ hsTorusOmega := by
    rintro θ hθ _ ⟨t, ht, rfl⟩
    exact hsTorusPhi_mem_omega ht hθ
  have h1I : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1I : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hAK : ∀ θ, Real.cos θ ≠ 0 → IsPreconnected (A ∪ K θ) := fun θ hθ =>
    IsPreconnected.union (hsTorusPhi (θ, 1))
      ⟨by rw [HS.closure_hypPlus]; exact Or.inr (hsTorusPhi_one θ), hsTorusPhi_mem_omega h1I hθ⟩
      ⟨1, h1I, rfl⟩ hAc (hKc θ)
  have hpA : HS.pole 2 ∈ A := ⟨subset_closure HS.pole_mem_hypPlus, hpole⟩
  rcases lt_or_ge (Causal.Flat.minkQ (y : 𝕄)) 0 with hq | hq
  · have h0 : Real.cos 0 ≠ 0 := by rw [Real.cos_zero]; exact one_ne_zero
    refine ⟨(A ∪ K 0) ∪ B, union_subset (union_subset inter_subset_right (hKΩ 0 h0))
      inter_subset_right, Or.inl (Or.inl hpA), ?_, ?_⟩
    · have hyr : HS.region y = .hypPlus ∨ HS.region y = .hypMinus := by
        unfold HS.region
        split_ifs with h1 h2 <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hq (by linarith)
      rcases hyr with h | h
      · exact Or.inl (Or.inl ⟨subset_closure (HS.mem_piece_iff_region.2 h), hy⟩)
      · exact Or.inr ⟨subset_closure (HS.mem_piece_iff_region.2 h), hy⟩
    · exact IsPreconnected.union (hsTorusPhi (0, -1)) (Or.inr ⟨-1, hm1I, rfl⟩)
        ⟨by rw [HS.closure_hypMinus]; exact Or.inr (hsTorusPhi_neg_one 0),
          hsTorusPhi_mem_omega hm1I h0⟩ (hAK 0 h0) hBc
  · have hyc : y ∈ HS.closedDS := hq
    obtain ⟨θ, hθc, hθs⟩ := exists_angle (hsTorusX_sq_add_Y_sq hyc)
    have hX := (mem_hsTorusOmega_iff_of_mem_closedDS hyc).1 hy
    have hθ : Real.cos θ ≠ 0 := by rw [hθc]; exact hX
    have ht2 := (HS.closedDS_coord hyc).2
    have hyK : y ∈ K θ := by
      have htI : (y : 𝕄).1 ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ht2)
      refine ⟨(y : 𝕄).1, htI, Subtype.ext ?_⟩
      show ((hsTorusPhi (θ, (y : 𝕄).1) : HS 2) : 𝕄) = y
      rw [coe_hsTorusPhi htI]
      have he : mink3 1 (Real.cos θ) (Real.sin θ) = nullDir 1 (y : 𝕄) :=
        mink3_ext rfl (by rw [mink3_snd_zero, hθc]; rfl) (by rw [mink3_snd_one, hθs]; rfl)
      rw [he]
      exact leafPt_nullDir (one_pow 2) ht2
    exact ⟨A ∪ K θ, union_subset inter_subset_right (hKΩ θ hθ), Or.inl hpA, Or.inr hyK, hAK θ hθ⟩

theorem connectedSpace_pillow (ζ : ℝ) : ConnectedSpace (Pillow ζ) := by
  haveI : ConnectedSpace (HSTorus ζ) := isConnected_iff_connectedSpace.1 isConnected_omega
  haveI : ConnectedSpace (Tor ζ) := Quotient.instConnectedSpace
  exact Quotient.instConnectedSpace

end Connected

end GX.TorusPillow
