import GX.BBS.PosposThreshold
import GX.BBS.QuotientCircle

/-!
# In the destruction regime the lifted pospos return map is conjugate to a translation

Research target `T-bbs-pospos-conjugacy` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N58 § 2, piece (ii) of the causality of the surgered de Sitter region of `bbsrem:pospos`,
`papers/bbs/legacy/labeled/colI_v1.tex` l.2169–2171). No label is marked: `bbsrem:pospos`
(marked in `GX.BBS.HSModelGamma`) claims the surgered surface and the causality of its de Sitter region, which this
file does not build; it proves the real-line conjugacy that the time function `φ(ũ) − φ(ṽ)` of
N58 § 2 needs. 0 `sorry`, standard axioms only.

> But if the surgery is performed in the negative way, with a sufficiently big parabolic
> element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
> foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de
> Sitter region, which is therefore causal. (l.2169–2171)

## Main declarations

* **(1) Generic, on `ℝ`**, for `h : ℝ → ℝ` continuous with `t < h t` for every `t`:
  every forward orbit tends to `+∞` (`GX.tendsto_iterate_atTop_of_lt_self`) and every backward
  orbit, where one exists, to `−∞` (`GX.tendsto_atBot_of_backward_orbit`). If `h` is moreover
  strictly increasing, there is a continuous strictly increasing `φ` with `φ (h t) = φ t + 1`
  (`GX.exists_strictMono_conj_add_one`); if `h` is also onto, `φ` is an increasing homeomorphism
  of `ℝ` with `φ t₀ = 0` at a chosen `t₀` (`GX.exists_homeomorph_conj_add_one`, from the strict
  fundamental domain `GX.exists_reparam_conj_add_one`). Surjectivity is not automatic:
  `GX.conjTranslation_exp_instance` (`h = exp`: no backward orbit from `0`, a conjugacy `φ` onto
  a proper subset of `ℝ`, none by a homeomorphism). A conjugacy forces `h t ≠ t`
  (`GX.apply_ne_of_conj_add_one`) and an onto conjugacy forces `h` onto
  (`GX.surjective_of_conj_add_one`).
* **(2) Lift form**, for `g ∈ SL(2,ℝ)`, `a < b` and a lift `f` of `g` with `f a = b`:
  `(∀ t, t < f t) ↔ (g fixes no point outside proj '' [a, b])`
  (`GX.IsSLLift.forall_lt_self_iff_arc`; the two halves `GX.IsSLLift.lt_self_of_arc` and
  `GX.IsSLLift.exists_apply_eq_of_arc`); then `f` is conjugate to `s ↦ s + 1` by an increasing
  homeomorphism (`GX.IsSLLift.exists_homeomorph_conj_of_arc`). A lift with a fixed point has
  `t < f t + 1` everywhere (`GX.IsSLLift.lt_add_one_of_apply_eq`).
* **(3) Pospos**, `ζ > 0`, `z₀ > 0`, `a = ptLift (e^ζ z₀) < b = ptLift z₀`: the lift `h` of
  `GX.Pospos.R ζ z₀ λ` with `h a = b` exists (`GX.Pospos.exists_isSLLift_R_end`) and
  `(∀ t, t < h t) ↔ tanh(ζ/4) < λz₀` (`GX.Pospos.forall_lt_self_iff`); in that regime `h` is
  conjugate to `s ↦ s + 1` (`GX.Pospos.exists_conj_translation`), and the conjugacy exists
  exactly there (`GX.Pospos.exists_conj_translation_iff`).
* **Instances** `ζ = z₀ = 1`: `GX.Pospos.posposConjugacy_one_instance` (`λ = 1`: the lift with
  `h (ptLift e) = ptLift 1` is `> id` and conjugate to the translation) and
  `GX.Pospos.posposConjugacy_survival_instance` (`λ = −1`: that lift has a fixed point and no map
  `φ` with `φ ∘ h = φ + 1`; the other lift `h + 1` is `> id` and conjugate to the translation).

## Hypothesis checklist

| N58 § 2 / roadmap | here |
|---|---|
| (1) `h` continuous, strictly increasing, `t < h t` | ✓ carried; the orbit statements need no monotonicity (⚠ weakened) |
| (1) « `h` is a homeomorphism of `ℝ`, surjective by IVT and unboundedness » | not derivable: `exp` (`conjTranslation_exp_instance`); the homeomorphism form assumes `h` onto, the general form gives `φ` continuous, strictly increasing, not onto |
| (2) `a < b`, `g • proj a = proj b`, no fixed point outside the arc | ✓ carried, as a lift `f` with `f a = b` (it implies the end map); shown equivalent to `f > id` |
| (3) `ζ > 0`, `z₀ > 0`, `tanh(ζ/4) < λz₀` | ✓ carried, and shown necessary (`forall_lt_self_iff`, `exists_conj_translation_iff`) |
| (3) instance « no lift of `R 1 1 (−1)` is fixed-point free » | read for the lift with `h a = b`; the lift `h + 1` is fixed-point free (`posposConjugacy_survival_instance`) |

## SCOPE (disclosed)

* **(a) Not here.** The surgered region, the time function `ψ = φ(ũ) − φ(ṽ)` and its monotonicity
  (T-bbs-pospos-causal), the label arc (T-bbs-ds-label-causal).
* **(b) The sign.** Every statement is in `λ`. `λ` here is the opposite of that of the surgery `GX.PosposGlue.parab`
  (`GX.BBS.HSPosposLeafReturn`, SCOPE (b)), for which the printed « negative way » (l.2169) is `λ < 0`
  (DEC-388 (h)): here it is `λ > 0`.
* **(c) Nothing printed is asserted or refuted.**
* **(d) Imports.** `GX.BBS.QuotientCircle` is imported besides `GX.BBS.PosposThreshold`, to reuse
  its fundamental-domain conjugacy `GX.exists_reparam_conj_add_one`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.PosposThreshold` and `GX.BBS.QuotientCircle` (no `Causal.*` directly, DEC-33).
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups

namespace GX

/-! ## 1. Generic: a continuous map above the identity -/

/-- **Forward orbits go to `+∞`**: a bounded increasing orbit would converge to a fixed point. -/
theorem tendsto_iterate_atTop_of_lt_self {h : ℝ → ℝ} (hc : Continuous h)
    (hlt : ∀ t, t < h t) (t : ℝ) : Tendsto (fun n : ℕ => h^[n] t) atTop atTop := by
  have hmono : Monotone fun n : ℕ => h^[n] t := monotone_nat_of_le_succ fun n => by
    simp only [Function.iterate_succ_apply']; exact (hlt _).le
  refine tendsto_atTop_atTop_of_monotone' hmono fun hbdd => ?_
  have ht := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ n : ℕ, h^[n] t
  have e1 : Tendsto (fun n : ℕ => h (h^[n] t)) atTop (𝓝 (h L)) := (hc.tendsto L).comp ht
  have e2 : Tendsto (fun n : ℕ => h (h^[n] t)) atTop (𝓝 L) := by
    have := ht.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Function.iterate_succ_apply']
  exact (hlt L).ne' (tendsto_nhds_unique e1 e2)

/-- **Backward orbits go to `−∞`**: any sequence `u` with `h (u (n + 1)) = u n`. -/
theorem tendsto_atBot_of_backward_orbit {h : ℝ → ℝ} (hc : Continuous h)
    (hlt : ∀ t, t < h t) {u : ℕ → ℝ} (hu : ∀ n, h (u (n + 1)) = u n) :
    Tendsto u atTop atBot := by
  have hanti : Antitone u := antitone_nat_of_succ_le fun n => by
    rw [← hu n]; exact (hlt _).le
  by_cases hb : BddBelow (range u)
  · exfalso
    have ht := tendsto_atTop_ciInf hanti hb
    set L := ⨅ n, u n
    have e1 : Tendsto (fun n => h (u (n + 1))) atTop (𝓝 (h L)) :=
      (hc.tendsto L).comp (ht.comp (tendsto_add_atTop_nat 1))
    have e2 : Tendsto (fun n => h (u (n + 1))) atTop (𝓝 L) := by
      simp only [hu]; exact ht
    exact (hlt L).ne' (tendsto_nhds_unique e1 e2)
  · rw [tendsto_atBot]
    intro c
    have : ∃ n, u n < c := by
      by_contra hcon
      push Not at hcon
      exact hb ⟨c, by rintro _ ⟨n, rfl⟩; exact hcon n⟩
    obtain ⟨n, hn⟩ := this
    exact eventually_atTop.2 ⟨n, fun m hm => (hanti hm).trans hn.le⟩

/-- A map conjugate to the translation by `1` has no fixed point. -/
theorem apply_ne_of_conj_add_one {h φ : ℝ → ℝ} (hφ : ∀ t, φ (h t) = φ t + 1) (t : ℝ) :
    h t ≠ t := by
  intro he
  have := hφ t
  rw [he] at this
  linarith

/-- A map conjugate to the translation by `1` through a bijection is onto. -/
theorem surjective_of_conj_add_one {h φ : ℝ → ℝ} (hφ : Function.Bijective φ)
    (hconj : ∀ t, φ (h t) = φ t + 1) : Function.Surjective h := by
  intro y
  obtain ⟨x, hx⟩ := hφ.2 (φ y - 1)
  refine ⟨x, hφ.1 ?_⟩
  rw [hconj, hx]
  ring

/-- A continuous map without fixed point lying above the identity at one point lies above it
everywhere. -/
theorem forall_lt_self_of_ne {h : ℝ → ℝ} (hc : Continuous h) (hne : ∀ t, h t ≠ t) {a : ℝ}
    (ha : a < h a) : ∀ t, t < h t := by
  intro t
  by_contra hle
  push Not at hle
  have hlt' : h t < t := lt_of_le_of_ne hle (hne t)
  obtain ⟨c, -, hc0⟩ := intermediate_value_uIcc (a := a) (b := t) (f := fun x => h x - x)
    (hc.sub continuous_id).continuousOn
    (show (0 : ℝ) ∈ uIcc (h a - a) (h t - t) from
      mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
  exact hne c (by simp only at hc0; linarith)

/-- **(1), onto form.** An increasing homeomorphism `h` of `ℝ` with `t < h t` is conjugate to
`s ↦ s + 1` by an increasing homeomorphism `φ` of `ℝ`, normalised by `φ t₀ = 0`. -/
theorem exists_homeomorph_conj_add_one {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMono h)
    (hs : Function.Surjective h) (hlt : ∀ t, t < h t) (t₀ : ℝ) :
    ∃ φ : ℝ ≃ₜ ℝ, StrictMono φ ∧ φ t₀ = 0 ∧ ∀ t, φ (h t) = φ t + 1 := by
  obtain ⟨ψ, -, hψm, hψr, hψ0, hψf⟩ := exists_reparam_conj_add_one ordConnected_univ
    (mem_univ t₀) ⟨mapsTo_univ _ _, hm.injective.injOn, surjOn_univ.2 hs⟩ (hm.strictMonoOn _)
    hc.continuousOn (fun x _ => hlt x)
  have hψs : Function.Surjective ψ := range_eq_univ.1 hψr
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective ψ hψm hψs with he
  have hea : ∀ s, e s = ψ s := fun _ => rfl
  refine ⟨e.symm.toHomeomorph, e.symm.strictMono, ?_, fun t => ?_⟩
  · show e.symm t₀ = 0
    rw [OrderIso.symm_apply_eq, hea, hψ0]
  · show e.symm (h t) = e.symm t + 1
    rw [OrderIso.symm_apply_eq, hea, hψf, ← hea, e.apply_symm_apply]

/-- **(1), general form.** A continuous strictly increasing `h` with `t < h t` (not necessarily
onto) has a continuous strictly increasing `φ` with `φ (h t) = φ t + 1`. -/
theorem exists_strictMono_conj_add_one {h : ℝ → ℝ} (hc : Continuous h) (hm : StrictMono h)
    (hlt : ∀ t, t < h t) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ ∀ t, φ (h t) = φ t + 1 := by
  -- an increasing homeomorphism `h'` above the identity, equal to `h` on `[0, ∞)`
  set h' : ℝ → ℝ := fun t => h (max t 0) + min t 0 with hh'
  have h'eq : ∀ t, 0 ≤ t → h' t = h t := fun t ht => by
    simp only [hh', max_eq_left ht, min_eq_right ht, add_zero]
  have h'c : Continuous h' :=
    (hc.comp (continuous_id.max continuous_const)).add (continuous_id.min continuous_const)
  have h'lt : ∀ t, t < h' t := fun t => by
    have h1 := hlt (max t 0)
    have h2 := max_add_min t 0
    simp only [hh']
    linarith
  have h'm : StrictMono h' := by
    intro s t hst
    simp only [hh']
    rcases le_or_gt t 0 with ht | ht
    · have hs : s ≤ 0 := by linarith
      rw [max_eq_right hs, max_eq_right ht, min_eq_left hs, min_eq_left ht]
      linarith
    · rw [max_eq_left ht.le, min_eq_right ht.le]
      have h1 : min s 0 ≤ 0 := min_le_right _ _
      linarith [hm (max_lt hst ht)]
  have h's : Function.Surjective h' := by
    intro y
    have hl : h' (min (y - h 0) 0) ≤ y := by
      simp only [hh']
      rw [max_eq_right (min_le_right _ _), min_eq_left (min_le_right _ _)]
      linarith [min_le_left (y - h 0) 0]
    have hu : y ≤ h' (max y 0) := (le_max_left y 0).trans (h'lt _).le
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc ((min_le_right _ _).trans (le_max_right _ _))
      h'c.continuousOn ⟨hl, hu⟩
    exact ⟨x, hx⟩
  obtain ⟨φ', hφ'm, -, hφ'⟩ := exists_homeomorph_conj_add_one h'c h'm h's h'lt 0
  -- `φ = φ' ∘ hᵏ − k`, for any `k` with `hᵏ t ≥ 0`
  have hnn : ∀ x, 0 ≤ x → 0 ≤ h x := fun x hx => hx.trans (hlt x).le
  have hit_nn : ∀ (j : ℕ) (x : ℝ), 0 ≤ x → 0 ≤ h^[j] x := by
    intro j
    induction j with
    | zero => intro x hx; exact hx
    | succ j ih => intro x hx; rw [Function.iterate_succ_apply']; exact hnn _ (ih x hx)
  have hext : ∀ (t : ℝ) (i j : ℕ), i ≤ j → 0 ≤ h^[i] t → 0 ≤ h^[j] t := by
    intro t i j hij hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [add_comm i d, Function.iterate_add_apply]
    exact hit_nn d _ hi
  have hφ'it : ∀ (j : ℕ) (x : ℝ), 0 ≤ x → φ' (h^[j] x) = φ' x + j := by
    intro j
    induction j with
    | zero => intro x _; simp
    | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply', ← h'eq _ (hit_nn j x hx), hφ', ih x hx]
      push_cast; ring
  have hex : ∀ t, ∃ n : ℕ, 0 ≤ h^[n] t := fun t =>
    ((tendsto_iterate_atTop_of_lt_self hc hlt t).eventually (eventually_ge_atTop 0)).exists
  set K : ℝ → ℕ := fun t => (hex t).choose with hKdef
  have hK : ∀ t, 0 ≤ h^[K t] t := fun t => (hex t).choose_spec
  set φ : ℝ → ℝ := fun t => φ' (h^[K t] t) - K t with hφdef
  have key : ∀ (t : ℝ) (k : ℕ), 0 ≤ h^[k] t → φ t = φ' (h^[k] t) - k := by
    intro t k hk
    have gen : ∀ (i j : ℕ), i ≤ j → 0 ≤ h^[i] t → φ' (h^[j] t) - j = φ' (h^[i] t) - i := by
      intro i j hij hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [add_comm i d, Function.iterate_add_apply, hφ'it d _ hi]
      push_cast; ring
    show φ' (h^[K t] t) - K t = _
    rcases le_total (K t) k with h1 | h1
    · exact (gen _ _ h1 (hK t)).symm
    · exact gen _ _ h1 hk
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    have hpos : 0 < h^[K t + 1] t := by
      rw [Function.iterate_succ_apply']; exact (hK t).trans_lt (hlt _)
    have hck : Continuous (h^[K t + 1]) := hc.iterate _
    have hev : (fun s => φ' (h^[K t + 1] s) - ((K t + 1 : ℕ) : ℝ)) =ᶠ[𝓝 t] φ := by
      filter_upwards [(hck.isOpen_preimage _ isOpen_Ioi).mem_nhds hpos] with s hs
      exact (key s _ (le_of_lt hs)).symm
    exact (((φ'.continuous.comp hck).sub continuous_const).continuousAt).congr hev
  · intro s t hst
    have hs : 0 ≤ h^[max (K s) (K t)] s := hext s _ _ (le_max_left _ _) (hK s)
    have ht : 0 ≤ h^[max (K s) (K t)] t := hext t _ _ (le_max_right _ _) (hK t)
    rw [key s _ hs, key t _ ht]
    have := hφ'm ((hm.iterate (max (K s) (K t))) hst)
    linarith
  · intro t
    have h1 : 0 ≤ h^[K t] (h t) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']; exact hnn _ (hK t)
    rw [key (h t) (K t) h1, key t (K t) (hK t), ← Function.iterate_succ_apply,
      Function.iterate_succ_apply', ← h'eq _ (hK t), hφ']
    ring

/-- **The instance `h = exp`**: continuous, strictly increasing, above the identity, not onto,
with no backward orbit from `0`; it has a continuous strictly increasing conjugacy to the
translation, and none by a homeomorphism of `ℝ`. -/
theorem conjTranslation_exp_instance :
    Continuous Real.exp ∧ StrictMono Real.exp ∧ (∀ t, t < Real.exp t) ∧
      ¬ Function.Surjective Real.exp ∧
      (¬ ∃ u : ℕ → ℝ, u 0 = 0 ∧ ∀ n, Real.exp (u (n + 1)) = u n) ∧
      (∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ ∀ t, φ (Real.exp t) = φ t + 1) ∧
      ∀ φ : ℝ ≃ₜ ℝ, ¬ ∀ t, φ (Real.exp t) = φ t + 1 := by
  have hlt : ∀ t, t < Real.exp t := fun t => by linarith [Real.add_one_le_exp t]
  have hns : ¬ Function.Surjective Real.exp := fun hs => by
    obtain ⟨x, hx⟩ := hs 0
    exact (Real.exp_pos x).ne' hx
  refine ⟨Real.continuous_exp, Real.exp_strictMono, hlt, hns, ?_,
    exists_strictMono_conj_add_one Real.continuous_exp Real.exp_strictMono hlt, ?_⟩
  · rintro ⟨u, hu0, hu⟩
    have := hu 0
    rw [hu0] at this
    exact (Real.exp_pos _).ne' this
  · intro φ hφ
    exact hns (surjective_of_conj_add_one φ.bijective hφ)

/-! ## 2. Lift form -/

/-- A lift commutes with the integer translations. -/
theorem IsSLLift.apply_add_intCast {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f) (s : ℝ)
    (n : ℤ) : f (s + n) = f s + n := by
  rw [hf.map_add_int_mul (k := 1) (fun t => by rw [hf.add_one]; push_cast; ring) n s, Int.cast_one, mul_one]

/-- **A lift above the arc's end map has no fixed point.** `f` lifts `g`, `f a = b` with `a < b`,
and `g` fixes no point outside `proj '' [a, b]`: then `t < f t` for every `t`. -/
theorem IsSLLift.lt_self_of_arc {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f) {a b : ℝ}
    (hab : a < b) (hfa : f a = b) (hfix : ∀ w ∉ RP1.proj '' Icc a b, g • w ≠ w) :
    ∀ t, t < f t := by
  have hne : ∀ x, f x ≠ x := by
    intro x hx
    have hg : g • RP1.proj x = RP1.proj x := by rw [← hf.proj_apply, hx]
    have hmem : RP1.proj x ∈ RP1.proj '' Icc a b := by
      by_contra hn
      exact hfix _ hn hg
    obtain ⟨s, hs, hsx⟩ := hmem
    obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 hsx.symm
    have hfs : f s = s := by
      have := hf.apply_add_intCast s n
      rw [← hn, hx] at this
      linarith
    rcases eq_or_lt_of_le hs.1 with hsa | hsa
    · rw [← hsa, hfa] at hfs
      linarith
    · have := hf.strictMono hsa
      rw [hfa, hfs] at this
      linarith [hs.2]
  exact forall_lt_self_of_ne hf.continuous hne (by rw [hfa]; exact hab)

/-- **Conversely**, a fixed point of `g` outside the arc lifts to a fixed point of `f` in
`(b, a + 1)`. -/
theorem IsSLLift.exists_apply_eq_of_arc {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f)
    {a b : ℝ} (hab : a < b) (hfa : f a = b) {w : RP1} (hw : w ∉ RP1.proj '' Icc a b)
    (hgw : g • w = w) : ∃ y ∈ Ioo b (a + 1), f y = y := by
  obtain ⟨y, hy, rfl⟩ := RP1.exists_mem_Ioo_proj_eq hab.le hw
  refine ⟨y, hy, ?_⟩
  have hp : RP1.proj (f y) = RP1.proj y := by rw [hf.proj_apply, hgw]
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 hp
  have h1 : b < f y := by rw [← hfa]; exact hf.strictMono (hab.trans hy.1)
  have h2 : f y < b + 1 := by rw [← hfa, ← hf.add_one]; exact hf.strictMono hy.2
  have hn1 : (-1 : ℝ) < n := by linarith [hy.1, hy.2]
  have hn2 : (n : ℝ) < 1 := by linarith [hy.1, hy.2]
  have hn1' : (-1 : ℤ) < n := by exact_mod_cast hn1
  have hn2' : n < (1 : ℤ) := by exact_mod_cast hn2
  have hn0 : n = 0 := by omega
  rw [hn, hn0, Int.cast_zero, add_zero]

/-- **(2)** `f > id` iff `g` fixes no point outside the arc. -/
theorem IsSLLift.forall_lt_self_iff_arc {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f)
    {a b : ℝ} (hab : a < b) (hfa : f a = b) :
    (∀ t, t < f t) ↔ ∀ w ∉ RP1.proj '' Icc a b, g • w ≠ w := by
  refine ⟨fun H w hw hgw => ?_, hf.lt_self_of_arc hab hfa⟩
  obtain ⟨y, -, hy⟩ := hf.exists_apply_eq_of_arc hab hfa hw hgw
  exact (H y).ne' hy

/-- **(2), the conjugacy.** Under the hypotheses of `GX.exists_pow_smul_mem_arc`, the lift `f`
with `f a = b` is conjugate to `s ↦ s + 1` by an increasing homeomorphism of `ℝ`. -/
theorem IsSLLift.exists_homeomorph_conj_of_arc {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f)
    {a b : ℝ} (hab : a < b) (hfa : f a = b) (hfix : ∀ w ∉ RP1.proj '' Icc a b, g • w ≠ w)
    (t₀ : ℝ) : (∀ t, t < f t) ∧
      ∃ φ : ℝ ≃ₜ ℝ, StrictMono φ ∧ φ t₀ = 0 ∧ ∀ t, φ (f t) = φ t + 1 := by
  have hlt := hf.lt_self_of_arc hab hfa hfix
  exact ⟨hlt, exists_homeomorph_conj_add_one hf.continuous hf.strictMono hf.bijective.2 hlt t₀⟩

/-- A lift with a fixed point moves no point by `1` or more backwards: `t < f t + 1`. -/
theorem IsSLLift.lt_add_one_of_apply_eq {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f) {y : ℝ}
    (hy : f y = y) (t : ℝ) : t < f t + 1 := by
  have h1 : ((⌊t - y⌋ : ℤ) : ℝ) ≤ t - y := Int.floor_le _
  have h2 : t - y < ((⌊t - y⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : f (y + ⌊t - y⌋) ≤ f t := hf.strictMono.monotone (by linarith)
  rw [hf.apply_add_intCast, hy] at h3
  linarith

namespace Pospos

/-! ## 3. The pospos return map -/

/-- The lift of `E` is the non-degenerate interval `[ptLift (e^ζ z₀), ptLift z₀]`. -/
theorem ptLift_exp_mul_lt {ζ z₀ : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀) :
    ptLift (Real.exp ζ * z₀) < ptLift z₀ :=
  ptLift_strictAnti (lt_mul_of_one_lt_left hz₀ (Real.one_lt_exp_iff.2 hζ))

/-- The lift of `R_λ` sending the end `ptLift (e^ζ z₀)` of the lift of `E` to its other end. -/
theorem exists_isSLLift_R_end (ζ z₀ l : ℝ) :
    ∃ h : ℝ → ℝ, IsSLLift (R ζ z₀ l) h ∧ h (ptLift (Real.exp ζ * z₀)) = ptLift z₀ := by
  obtain ⟨f, hf⟩ := exists_isSLLift (R ζ z₀ l)
  have hend : R ζ z₀ l • RP1.proj (ptLift (Real.exp ζ * z₀)) = RP1.proj (ptLift z₀) := by
    rw [proj_ptLift, proj_ptLift, R_smul_pt_exp_mul]
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 ((hf.proj_apply _).trans hend)
  exact ⟨_, hf.add_int (-n), by rw [hn]; push_cast; ring⟩

/-- **(3) The threshold, on the lift**: the lift `h` of `R_λ` with
`h (ptLift (e^ζ z₀)) = ptLift z₀` lies above the identity iff `λz₀ > tanh(ζ/4)`. -/
theorem forall_lt_self_iff {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀) {h : ℝ → ℝ}
    (hh : IsSLLift (R ζ z₀ l) h) (hend : h (ptLift (Real.exp ζ * z₀)) = ptLift z₀) :
    (∀ t, t < h t) ↔ Real.tanh (ζ / 4) < l * z₀ := by
  rw [hh.forall_lt_self_iff_arc (ptLift_exp_mul_lt hζ hz₀) hend,
    ← E_eq_proj_image hζ.le hz₀.le]
  constructor
  · intro H
    by_contra hl
    push Not at hl
    obtain ⟨w, hw, hfix⟩ := exists_fixed_notMem_E hζ hz₀ hl
    exact H w hw hfix
  · intro hl w hw
    exact R_smul_ne_of_notMem_E hζ hz₀ hl hw

/-- **(3) The conjugacy (N58 § 2 (ii))**: for `λz₀ > tanh(ζ/4)`, the lift `h` of `R_λ` with
`h (ptLift (e^ζ z₀)) = ptLift z₀` satisfies `t < h t` and is conjugate to `s ↦ s + 1` by an
increasing homeomorphism `φ` of `ℝ` (`φ ∘ h = φ + 1`), normalised by `φ t₀ = 0`. -/
theorem exists_conj_translation {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀)
    (hl : Real.tanh (ζ / 4) < l * z₀) {h : ℝ → ℝ} (hh : IsSLLift (R ζ z₀ l) h)
    (hend : h (ptLift (Real.exp ζ * z₀)) = ptLift z₀) (t₀ : ℝ) :
    (∀ t, t < h t) ∧ ∃ φ : ℝ ≃ₜ ℝ, StrictMono φ ∧ φ t₀ = 0 ∧ ∀ t, φ (h t) = φ t + 1 := by
  have hlt := (forall_lt_self_iff hζ hz₀ hh hend).2 hl
  exact ⟨hlt, exists_homeomorph_conj_add_one hh.continuous hh.strictMono hh.bijective.2 hlt t₀⟩

/-- **Sharp**: that lift has some map `φ` with `φ ∘ h = φ + 1` iff it has an increasing
homeomorphism doing so iff `λz₀ > tanh(ζ/4)`. -/
theorem exists_conj_translation_iff {ζ z₀ l : ℝ} (hζ : 0 < ζ) (hz₀ : 0 < z₀) {h : ℝ → ℝ}
    (hh : IsSLLift (R ζ z₀ l) h) (hend : h (ptLift (Real.exp ζ * z₀)) = ptLift z₀) :
    ((∃ φ : ℝ → ℝ, ∀ t, φ (h t) = φ t + 1) ↔ Real.tanh (ζ / 4) < l * z₀) ∧
      ((∃ φ : ℝ ≃ₜ ℝ, StrictMono φ ∧ ∀ t, φ (h t) = φ t + 1) ↔ Real.tanh (ζ / 4) < l * z₀) := by
  have h1 : (∃ φ : ℝ → ℝ, ∀ t, φ (h t) = φ t + 1) ↔ Real.tanh (ζ / 4) < l * z₀ := by
    refine ⟨fun ⟨φ, hφ⟩ => ?_, fun hl => ?_⟩
    · refine (forall_lt_self_iff hζ hz₀ hh hend).1 ?_
      exact forall_lt_self_of_ne hh.continuous (apply_ne_of_conj_add_one hφ)
        (by rw [hend]; exact ptLift_exp_mul_lt hζ hz₀)
    · obtain ⟨-, φ, -, -, hφ⟩ := exists_conj_translation hζ hz₀ hl hh hend 0
      exact ⟨φ, hφ⟩
  refine ⟨h1, fun ⟨φ, _, hφ⟩ => h1.1 ⟨φ, hφ⟩, fun hl => ?_⟩
  obtain ⟨-, φ, hφm, -, hφ⟩ := exists_conj_translation hζ hz₀ hl hh hend 0
  exact ⟨φ, hφm, hφ⟩

/-- **The instance `ζ = z₀ = λ = 1`** (`tanh(1/4) < 1`): the lift `h` of `R 1 1 1` with
`h (ptLift e) = ptLift 1` lies above the identity and is conjugate to the translation. -/
theorem posposConjugacy_one_instance :
    ∃ h : ℝ → ℝ, IsSLLift (R 1 1 1) h ∧ h (ptLift (Real.exp 1)) = ptLift 1 ∧
      (∀ t, t < h t) ∧ ∃ φ : ℝ ≃ₜ ℝ, StrictMono φ ∧ ∀ t, φ (h t) = φ t + 1 := by
  obtain ⟨h, hh, hend⟩ := exists_isSLLift_R_end 1 1 1
  rw [mul_one] at hend
  have hend' : h (ptLift (Real.exp 1 * 1)) = ptLift 1 := by rw [mul_one]; exact hend
  obtain ⟨hlt, φ, hφm, -, hφ⟩ :=
    exists_conj_translation one_pos one_pos tanh_quarter_one_lt_one hh hend' 0
  exact ⟨h, hh, hend, hlt, φ, hφm, hφ⟩

/-- **The instance `ζ = z₀ = 1`, `λ = −1`** (survival): the lift `h` of `R 1 1 (−1)` with
`h (ptLift e) = ptLift 1` exists, every such lift has a fixed point and no map `φ` with
`φ ∘ h = φ + 1`; the other lift `h + 1` lies above the identity and is conjugate to the
translation. -/
theorem posposConjugacy_survival_instance :
    (∃ h : ℝ → ℝ, IsSLLift (R 1 1 (-1)) h ∧ h (ptLift (Real.exp 1)) = ptLift 1) ∧
    ∀ h : ℝ → ℝ, IsSLLift (R 1 1 (-1)) h → h (ptLift (Real.exp 1)) = ptLift 1 →
      (∃ y, h y = y) ∧ (¬ ∃ φ : ℝ → ℝ, ∀ t, φ (h t) = φ t + 1) ∧
      (∀ t, t < h t + 1) ∧
      ∃ φ : ℝ ≃ₜ ℝ, StrictMono φ ∧ ∀ t, φ (h t + 1) = φ t + 1 := by
  refine ⟨?_, fun h hh hend => ?_⟩
  · obtain ⟨h, hh, hend⟩ := exists_isSLLift_R_end 1 1 (-1)
    rw [mul_one] at hend
    exact ⟨h, hh, hend⟩
  have hend' : h (ptLift (Real.exp 1 * 1)) = ptLift 1 := by rw [mul_one]; exact hend
  obtain ⟨w, hw, hfix⟩ :=
    exists_fixed_notMem_E one_pos one_pos neg_one_lt_tanh_quarter_one.le
  rw [E_eq_proj_image zero_le_one zero_le_one] at hw
  obtain ⟨y, -, hy⟩ := hh.exists_apply_eq_of_arc (ptLift_exp_mul_lt one_pos one_pos) hend' hw hfix
  have hlt1 : ∀ t, t < h t + 1 := hh.lt_add_one_of_apply_eq hy
  refine ⟨⟨y, hy⟩, fun ⟨φ, hφ⟩ => apply_ne_of_conj_add_one hφ y hy, hlt1, ?_⟩
  obtain ⟨φ, hφm, -, hφ⟩ := exists_homeomorph_conj_add_one (h := fun t => h t + 1)
    (hh.continuous.add continuous_const) (fun s t hst => add_lt_add_left (hh.strictMono hst) 1)
    (fun z => by
      obtain ⟨x, hx⟩ := hh.bijective.2 (z - 1)
      exact ⟨x, by simp only [hx]; ring⟩) hlt1 0
  exact ⟨φ, hφm, hφ⟩

end Pospos

end GX
