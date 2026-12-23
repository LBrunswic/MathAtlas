import Causal.Galileo
import Causal.GluingModels.Minimal
import Causal.GluingModels.NonMinimal
import Causal.NoGluing.Basic

/-!
# Galileo's spacetime as printed: a precausality, which glues over a point and not over `ℝⁿ`, `n ≥ 1`

Programme target `T-abs-gluing-retype-constructions` (DEC-167, DEC-309;
`lean-causal/docs/GLUING-DESIGN.md`, §§ 3–4, step 2). Not marked: `rem:galileo_spacetime_not_strongly`
— `ETT.tex:670`, `ex:causalities_lines` — `ETT.tex:265`. ETT-layer imports only, no model; the one
metric notion is the unit circle, an instance. It restates, for the precausalities
`NoGluing.galileoOn X` and `NoGluing.galileo n`, every theorem of `Causal.Galileo`,
`Causal.GluingModels.NonMinimal` and `Causal.GluingModels.Minimal` on the causalities
`Causal.galileoOn X` and `Causal.galileo n`, under the same name with `NoGluing` after
`Causal`.

> Galileo's spacetime $(\RR^{n+1},\leq,\ll)$, where for every open $\U$,
> $$(t,x_1,\cdots,x_n)\ll_{\U}  (t',x_1',\cdots,x_n')$$ if $t<t'$ and both points lie in the same
> connected component of $\U$; and $p\leq_\U q$ if $p\ll_\U q$ or $p=q$.
> (`ex:causalities_lines`, item 4, `ETT.tex:273`)

> Galileo's spacetime is not strongly causal: if a causally convex open set contains two
> points with distinct times $t_0<t_1$ --- and every non-empty open set does --- then it contains the
> whole slab $\{t_0<t<t_1\}$, so no point has a basis of causally convex neighbourhoods.
> (`rem:galileo_spacetime_not_strongly`, `ETT.tex:670`)

* **The object** — `galileoOn X`, over `ℝ × X`, and `galileo n`, over `ℝ × ℝⁿ`; its chronology is open
  when `ℝ × X` is locally connected (`galileoOn_openChronology`), as for `galileo n`
  (`galileo_openChronology`).
* **Gluing** — `galileo n` glues iff `n = 0` (`galileo_glues_iff`). Over `ℝ × X`: it glues when `X` has
  at most one point (`galileoOn_glues_of_subsingleton`), and does not when `X` retracts continuously
  onto `ℝ`, or only onto a compact interval (`galileoOn_not_glues`), as the circle does
  (`galileoOn_circle_not_glues`).
* **`n = 0`, a causality** — `galileoPoint X`, for `X` with at most one point.
* **The history it carries** (DEC-309) — the slab lemma `galileoOn_slab_subset`, the diamonds
  `galileoOn_diamond_top`, no basis of causally convex neighbourhoods
  (`galileoOn_not_convex_basis`), and `galileo_not_stronglyCausal`; the conjoined form
  `galileo_separates` says that the witness is causal, has an open chronology and does not glue.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| Galileo's spacetime as a causality | ⚠ restated: a precausality with `OpenChronology`; it does not glue for `n ≥ 1` |
| `ℝ^{n+1}`, `n` unrestricted | ✓ carried as `ℝ × (Fin n → ℝ)`; `n ≥ 1` where the paper's assertion is false for `n = 0` |
| `ℝ × X` locally connected | ⚠ weakened: asked by the open chronology alone |
| `galileoOn_not_glues`: `X` | ⚠ weakened: a continuous `f : X → ℝ` and a continuous `g : ℝ → X` with `f (g s) = s` on `[0, 2]`, not on `ℝ` |

## SCOPE (disclosed)

* **No reading is decided.** Whether item 4 of `ex:causalities_lines` means another causality is
  OQ-108 and OQ-155, open; they concern the rows of ETT. `Causal.galileoCurve` is a candidate which
  glues and stays a causality; its comparison with `galileo n` is
  `NoGluing.GalileoCurveForm`.
* Between the two cases, gluing is not decided here: the spaces `X` with several points and no pair
  `f`, `g` as above.
* `galileoLt` and its lemmas, `exists_before_after_of_mem_nhds`, the wall `galileoCup` and
  `galileo_point_segment` name no causality and are used from the library.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

namespace NoGluing

variable {X : Type*} [TopologicalSpace X]

/-! ### The object -/

variable (X) in
/-- `ex:causalities_lines`, item 4, over `ℝ × X`: **Galileo's spacetime** as printed, a precausality.
`p ≪_U q` iff `t < t'` and `q` lies in the connected component of `p` in `U`; `p ≤_U q` iff `p ≪_U q`
or `p = q ∈ U`. It has an open chronology when `ℝ × X` is locally connected
(`galileoOn_openChronology`). -/
def galileoOn : Precausality (ℝ × X) where
  le U p q := galileoLt U p q ∨ (p = q ∧ p ∈ U)
  lt := galileoLt
  le_mem_left h := h.elim (fun h => h.1) fun h => h.2
  le_mem_right h := h.elim galileoLt.mem_right fun h => h.1 ▸ h.2
  lt_mem_left h := h.1
  lt_mem_right h := h.mem_right
  le_refl hx := Or.inr ⟨rfl, hx⟩
  le_trans h₁ h₂ := by
    rcases h₁ with h₁ | ⟨rfl, -⟩
    · rcases h₂ with h₂ | ⟨rfl, -⟩
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inl h₁
    · exact h₂
  lt_trans h₁ h₂ := h₁.trans h₂
  le_mono hVU _ _ h := h.elim (fun h => Or.inl (h.mono hVU)) fun h => Or.inr ⟨h.1, hVU h.2⟩
  lt_mono hVU _ _ h := h.mono hVU

/-- Galileo's spacetime `ℝ^{n+1}`, carried as `ℝ × (Fin n → ℝ)`. -/
abbrev galileo (n : ℕ) : Precausality (ℝ × (Fin n → ℝ)) := galileoOn (Fin n → ℝ)

variable (X) in
/-- Galileo's spacetime has an open chronology, `ℝ × X` being locally connected: it is a causality but for gluing. -/
theorem galileoOn_openChronology [LocallyConnectedSpace (ℝ × X)] : (galileoOn X).OpenChronology where
  le_of_lt h := Or.inl h
  isOpen_lt_right := isOpen_galileoLt_right
  isOpen_lt_left := isOpen_galileoLt_left

theorem galileo_openChronology (n : ℕ) : (galileo n).OpenChronology :=
  galileoOn_openChronology (Fin n → ℝ)

variable {U : Opens (ℝ × X)} {p q r : ℝ × X}

@[simp] theorem galileoOn_lt : (galileoOn X).lt U p q ↔ galileoLt U p q := Iff.rfl

@[simp] theorem galileoOn_le :
    (galileoOn X).le U p q ↔ galileoLt U p q ∨ (p = q ∧ p ∈ U) := Iff.rfl

/-- A causal relation does not decrease time. -/
theorem galileoOn_le_fst (h : (galileoOn X).le U p q) : p.1 ≤ q.1 := by
  rcases h with h | ⟨rfl, -⟩
  · exact h.2.1.le
  · exact le_rfl

/-- Galileo's spacetime is causal: strong causality is strictly stronger than causality. -/
theorem galileoOn_isCausal : (galileoOn X).IsCausal := by
  intro p q hpq hqp
  rcases hpq with hpq | ⟨rfl, -⟩
  · exact absurd (galileoOn_le_fst hqp) (not_le.2 hpq.2.1)
  · rfl

/-! ### The full diamond is a slab -/

/-- On a connected `ℝ × X`, between two points of distinct times the full diamond of `M` is the
open slab together with its two vertices. -/
theorem galileoOn_diamond_top [ConnectedSpace (ℝ × X)] (hpq : p.1 < q.1) :
    (galileoOn X).diamond ⊤ p q = {r | p.1 < r.1 ∧ r.1 < q.1} ∪ {p, q} := by
  have hlt : ∀ a b : ℝ × X, galileoLt ⊤ a b ↔ a.1 < b.1 := fun a b => by
    simp [galileoLt, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  ext r
  rw [Precausality.mem_diamond, galileoOn_le, galileoOn_le, hlt, hlt]
  simp only [Opens.mem_top, and_true, mem_union, mem_setOf_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨h₁ | rfl, h₂ | rfl⟩
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
  · rintro (⟨h₁, h₂⟩ | rfl | rfl)
    · exact ⟨Or.inl h₁, Or.inl h₂⟩
    · exact ⟨Or.inr rfl, Or.inl hpq⟩
    · exact ⟨Or.inl hpq, Or.inr rfl⟩

/-- The slab lemma of `rem:galileo_spacetime_not_strongly`: a causally convex set containing two
points of times `t₀ < t₁` contains the whole slab `{t₀ < t < t₁}`. -/
theorem galileoOn_slab_subset [ConnectedSpace (ℝ × X)] {V : Set (ℝ × X)}
    (hV : (galileoOn X).CausallyConvexIn V ⊤) (hp : p ∈ V) (hq : q ∈ V) (hpq : p.1 < q.1) :
    {r : ℝ × X | p.1 < r.1 ∧ r.1 < q.1} ⊆ V := by
  intro r hr
  apply hV.2 p hp q hq
  rw [galileoOn_diamond_top hpq]
  exact Or.inl hr

/-- "No point has a basis of causally convex neighbourhoods", when the spatial factor `X` is
connected and has two points separated by an open set. -/
theorem galileoOn_not_convex_basis [ConnectedSpace (ℝ × X)] [T1Space X] [Nontrivial X]
    (p : ℝ × X) :
    ¬ ∀ N ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ N ∧ (galileoOn X).CausallyConvexIn V ⊤ := by
  intro h
  obtain ⟨x₁, hx₁⟩ := exists_ne (p.2 : X)
  -- the neighbourhood `ℝ × (X ∖ {x₁})` of `p`
  have hN : (univ ×ˢ {x₁}ᶜ : Set (ℝ × X)) ∈ 𝓝 p :=
    prod_mem_nhds Filter.univ_mem (isOpen_compl_singleton.mem_nhds hx₁.symm)
  obtain ⟨V, hV, hVN, hconv⟩ := h _ hN
  obtain ⟨a, ha, b, hb, hap, hpb⟩ := exists_before_after_of_mem_nhds hV
  have : ((p.1, x₁) : ℝ × X) ∈ V :=
    galileoOn_slab_subset hconv ha hb (hap.trans hpb) ⟨hap, hpb⟩
  exact (hVN this).2 rfl

/-- `rem:galileo_spacetime_not_strongly`, general form: Galileo's spacetime over `ℝ × X`,
`X` connected, `T1` and with two points, is not strongly causal. -/
theorem galileoOn_not_stronglyCausal [ConnectedSpace (ℝ × X)] [T1Space X] [Nontrivial X] :
    ¬ (galileoOn X).StronglyCausal := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact galileoOn_not_convex_basis ((0 : ℝ), x) fun N hN => h _ N hN

/-- `rem:galileo_spacetime_not_strongly`: Galileo's spacetime `ℝ^{n+1}`, `n ≥ 1`, is not
strongly causal. -/
theorem galileo_not_stronglyCausal (n : ℕ) (hn : 1 ≤ n) : ¬ (galileo n).StronglyCausal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact galileoOn_not_stronglyCausal (X := Fin (m + 1) → ℝ)

/-- The remark fails for `n = 0`: if the spatial factor is a point, Galileo's spacetime is
strongly causal. -/
theorem galileoOn_stronglyCausal_of_subsingleton [Subsingleton X] :
    (galileoOn X).StronglyCausal := by
  intro p N hN
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hN
  obtain ⟨l, h, ⟨hl, hh⟩, hlh⟩ := mem_nhds_iff_exists_Ioo_subset.1 hu
  have hvuniv : v = univ := by
    refine eq_univ_of_forall fun x => ?_
    rw [Subsingleton.elim x p.2]
    exact mem_of_mem_nhds hv
  refine ⟨Ioo l h ×ˢ univ, prod_mem_nhds (Ioo_mem_nhds hl hh) Filter.univ_mem, ?_, ?_⟩
  · rintro r ⟨hr1, -⟩
    exact huv ⟨hlh hr1, hvuniv ▸ trivial⟩
  · refine ⟨subset_univ _, fun a ha b hb r hr => ?_⟩
    rw [Precausality.mem_diamond] at hr
    exact ⟨⟨ha.1.1.trans_le (galileoOn_le_fst hr.1),
      (galileoOn_le_fst hr.2).trans_lt hb.1.2⟩, trivial⟩

/-- For `n = 0` Galileo's spacetime `ℝ^1` is strongly causal: `rem:galileo_spacetime_not_strongly`
needs `n ≥ 1`. -/
theorem galileo_zero_stronglyCausal : (galileo 0).StronglyCausal :=
  galileoOn_stronglyCausal_of_subsingleton (X := Fin 0 → ℝ)

/-! ### It does not glue, when the space retracts onto an interval -/

/-- **Galileo's spacetime over `ℝ × X` is not absolutely minimal** as soon as `X` has
a continuous `f : X → ℝ` and a continuous path `g` with `f (g s) = s` for `s ∈ [0, 2]`: a retraction
onto a compact interval. Outside the cup-shaped wall, `p = (1/2, g 0)` and
`q = (2, g 0)` lie in one connected component (a detour below the wall), so `p ≪_U q`. Over the
cover `{t > 1/4, t < 1/2}` every chain of localised steps from `p` stays in the cup
`{|f x| < 1, 1/2 ≤ t < 1}`: a step in `{t > 1/4}` stays in a component of `U ∩ {t > 1/4}`, which
the open sets `{|f x| < 1, t < 1}` and `{|f x| > 1} ∪ {t > 1}` split, and a step in `{t < 1/2}`
cannot start at a point with `t ≥ 1/2`. -/
theorem GluingModels.galileoOn_not_minimal (f : X → ℝ) (hf : Continuous f) (g : ℝ → X) (hg : Continuous g)
    (hfg : ∀ s ∈ Icc (0 : ℝ) 2, f (g s) = s) : ¬ (galileoOn X).AbsolutelyMinimal := by
  intro hmin
  have hfg0 : f (g 0) = 0 := hfg 0 ⟨le_rfl, zero_le_two⟩
  have hfg2 : f (g 2) = 2 := hfg 2 ⟨zero_le_two, le_rfl⟩
  set U := Causal.GluingModels.galileoCupOpens hf with hU
  have hUmem : ∀ r : ℝ × X, r ∈ U ↔ r ∉ Causal.GluingModels.galileoCup f := fun _ => Iff.rfl
  let p : ℝ × X := (1 / 2, g 0)
  let q : ℝ × X := (2, g 0)
  -- the detour
  have hpU : p ∈ U := by
    rw [hUmem]; rintro (⟨h, -⟩ | ⟨h, -⟩)
    · norm_num [p] at h
    · simp [p, hfg0] at h
  have hpq : q ∈ connectedComponentIn (U : Set (ℝ × X)) p := by
    have h1 : ((-1 : ℝ), g 0) ∈ connectedComponentIn (U : Set (ℝ × X)) p := by
      refine Causal.GluingModels.mem_connectedComponentIn_of_preconnected (T := (fun s => (s, g 0)) '' Icc (-1) (1 / 2))
        (isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn) ?_
        ⟨1 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩ ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩
        (mem_connectedComponentIn hpU)
      rintro _ ⟨s, hs, rfl⟩ (⟨h, -⟩ | ⟨h, -⟩)
      · simp only at h; linarith [hs.2]
      · simp [hfg0] at h
    have h2 : ((-1 : ℝ), g 2) ∈ connectedComponentIn (U : Set (ℝ × X)) p := by
      refine Causal.GluingModels.mem_connectedComponentIn_of_preconnected (T := (fun s => ((-1 : ℝ), g s)) '' Icc 0 2)
        (isPreconnected_Icc.image _ (continuous_const.prodMk hg).continuousOn) ?_
        ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩ ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩ h1
      rintro _ ⟨s, hs, rfl⟩ (⟨h, -⟩ | ⟨-, h, -⟩)
      · norm_num at h
      · norm_num at h
    have h3 : ((2 : ℝ), g 2) ∈ connectedComponentIn (U : Set (ℝ × X)) p := by
      refine Causal.GluingModels.mem_connectedComponentIn_of_preconnected (T := (fun s => (s, g 2)) '' Icc (-1) 2)
        (isPreconnected_Icc.image _ (continuous_id.prodMk continuous_const).continuousOn) ?_
        ⟨-1, ⟨le_rfl, by norm_num⟩, rfl⟩ ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩ h2
      rintro _ ⟨s, hs, rfl⟩ (⟨-, h⟩ | ⟨h, -⟩)
      · simp [hfg2] at h
      · simp [hfg2] at h
    refine Causal.GluingModels.mem_connectedComponentIn_of_preconnected (T := (fun s => ((2 : ℝ), g s)) '' Icc 0 2)
      (isPreconnected_Icc.image _ (continuous_const.prodMk hg).continuousOn) ?_
      ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩ h3
    rintro _ ⟨s, hs, rfl⟩ (⟨h, -⟩ | ⟨-, -, h⟩)
    · norm_num at h
    · norm_num at h
  have hlt : (galileoOn X).lt U p q := ⟨hpU, by norm_num [p, q], hpq⟩
  -- the cover and the trap
  let T₁ : Opens (ℝ × X) := ⟨{r | 1 / 4 < r.1}, isOpen_lt continuous_const continuous_fst⟩
  let T₂ : Opens (ℝ × X) := ⟨{r | r.1 < 1 / 2}, isOpen_lt continuous_fst continuous_const⟩
  have hS : ∀ z ∈ (⊤ : Opens (ℝ × X)), ∃ O ∈ ({T₁, T₂} : Set (Opens (ℝ × X))), z ∈ O := by
    intro z _
    by_cases hz : 1 / 4 < z.1
    · exact ⟨T₁, Or.inl rfl, hz⟩
    · exact ⟨T₂, Or.inr rfl, show z.1 < 1 / 2 by linarith [not_lt.1 hz]⟩
  have hc := ((Precausality.absolutelyMinimal_iff.1 hmin) _ hS U le_top p q).2 hlt
  let A : Set (ℝ × X) := {r | |f r.2| < 1 ∧ 1 / 2 ≤ r.1 ∧ r.1 < 1}
  have hφ : Continuous fun r : ℝ × X => |f r.2| := (hf.comp continuous_snd).abs
  let P₁ : Set (ℝ × X) := {r | |f r.2| < 1 ∧ r.1 < 1}
  let P₂ : Set (ℝ × X) := {r | 1 < |f r.2|} ∪ {r | 1 < r.1}
  have hP₁ : IsOpen P₁ :=
    (isOpen_lt hφ continuous_const).inter (isOpen_lt continuous_fst continuous_const)
  have hP₂ : IsOpen P₂ :=
    (isOpen_lt continuous_const hφ).union (isOpen_lt continuous_const continuous_fst)
  have hP : Disjoint P₁ P₂ := by
    rw [Set.disjoint_left]
    rintro r ⟨h1, h2⟩ (h | h)
    · exact absurd h1 (not_lt.2 h.le)
    · exact absurd h2 (not_lt.2 h.le)
  have hsplit : ((U ⊓ T₁ : Opens (ℝ × X)) : Set (ℝ × X)) ⊆ P₁ ∪ P₂ := by
    rintro r ⟨hrU, hrT⟩
    have hrT' : 1 / 4 < r.1 := hrT
    rw [SetLike.mem_coe, hUmem] at hrU
    rcases lt_trichotomy (|f r.2|) 1 with h | h | h
    · rcases lt_trichotomy r.1 1 with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact absurd (Or.inl ⟨h', h.le⟩) hrU
      · exact Or.inr (Or.inr h')
    · by_cases h' : r.1 ≤ 1
      · exact absurd (Or.inr ⟨h, by linarith, h'⟩) hrU
      · exact Or.inr (Or.inr (not_le.1 h'))
    · exact Or.inr (Or.inl h)
  have step : ∀ a b, a ∈ A → (∃ O ∈ ({T₁, T₂} : Set (Opens (ℝ × X))),
      (galileoOn X).lt (U ⊓ O) a b) → b ∈ A := by
    rintro a b ha ⟨O, hO, hab⟩
    obtain ⟨haUO, hab1, hbc⟩ := hab
    rcases hO with rfl | hO
    · have hcc : connectedComponentIn ((U ⊓ T₁ : Opens (ℝ × X)) : Set (ℝ × X)) a ⊆ P₁ :=
        isPreconnected_connectedComponentIn.subset_left_of_subset_union hP₁ hP₂ hP
          ((connectedComponentIn_subset _ _).trans hsplit)
          ⟨a, mem_connectedComponentIn haUO, ha.1, ha.2.2⟩
      obtain ⟨hb1, hb2⟩ := hcc hbc
      exact ⟨hb1, ha.2.1.trans hab1.le, hb2⟩
    · rw [mem_singleton_iff] at hO
      subst hO
      have : a.1 < 1 / 2 := haUO.2
      exact absurd ha.2.1 (not_le.2 this)
  have hpA : p ∈ A := ⟨by simp [p, hfg0], by norm_num [p], by norm_num [p]⟩
  have key : ∀ b, TransGen (fun a b => ∃ O ∈ ({T₁, T₂} : Set (Opens (ℝ × X))),
      (galileoOn X).lt (U ⊓ O) a b) p b → b ∈ A := by
    intro b hb
    induction hb with
    | single hab => exact step _ _ hpA hab
    | tail _ hbc ih => exact step _ _ ih hbc
  have hqA := (key q hc).2.2
  norm_num [q] at hqA

/-- **Galileo's spacetime `ℝ^{n+1}`, `n ≥ 1`, of `ex:causalities_lines` item 4 is not absolutely
minimal**: it is no causality. -/
theorem GluingModels.galileo_not_minimal (n : ℕ) (hn : 1 ≤ n) : ¬ (galileo n).AbsolutelyMinimal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact GluingModels.galileoOn_not_minimal (X := Fin (m + 1) → ℝ) (fun x => x 0) (continuous_apply 0)
    (fun s _ => s) (continuous_pi fun _ => continuous_id) fun _ _ => rfl

theorem GluingModels.galileo_not_hereditary (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∀ W, (galileo n).AbsolutelyMinimalOn W :=
  Causal.GluingModels.not_forall_of_not_absolutelyMinimal (GluingModels.galileo_not_minimal n hn)

/-- Galileo's spacetime over `ℝ × ℝ` is not absolutely minimal. -/
theorem GluingModels.galileoOn_real_not_minimal : ¬ (galileoOn ℝ).AbsolutelyMinimal :=
  GluingModels.galileoOn_not_minimal id continuous_id id continuous_id fun _ _ => rfl

/-- **Galileo's spacetime over `ℝ × X` does not glue** as soon as `X` has a continuous
`f : X → ℝ` and a continuous path `g` with `f (g s) = s` for `s ∈ [0, 2]` (DEC-167). -/
theorem galileoOn_not_glues (f : X → ℝ) (hf : Continuous f) (g : ℝ → X) (hg : Continuous g)
    (hfg : ∀ s ∈ Icc (0 : ℝ) 2, f (g s) = s) : ¬ (galileoOn X).Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal
    (GluingModels.galileoOn_not_minimal f hf g hg hfg)

/-- Galileo's spacetime over `ℝ × S¹` is not absolutely minimal: `f z = 2 z₁` on the unit circle, and
`g s = (√(1 - (s/2)²), s/2)` with `s` clamped to `[0, 2]`. The circle does not retract onto `ℝ`. -/
theorem GluingModels.galileoOn_circle_not_minimal :
    ¬ (galileoOn (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).AbsolutelyMinimal := by
  let u : ℝ → ℝ := fun s => max 0 (min s 2)
  have hu : Continuous u := by fun_prop
  have hm : ∀ s, (!₂[√(1 - (u s / 2) ^ 2), u s / 2] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro s
    have h0 : 0 ≤ u s := le_max_left _ _
    have h2 : u s ≤ 2 := max_le (by norm_num) (min_le_right _ _)
    have h3 : 0 ≤ 1 - (u s / 2) ^ 2 := by nlinarith
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    simp [Real.sq_sqrt h3]
  refine GluingModels.galileoOn_not_minimal (fun z => 2 * z.1 1) (by fun_prop) (fun s => ⟨_, hm s⟩)
    (Continuous.subtype_mk (by fun_prop) _) ?_
  intro s hs
  have : u s = s := by simp only [u]; rw [min_eq_left hs.2, max_eq_right hs.1]
  simp [this]; ring

/-- **Galileo's spacetime over `ℝ × S¹` does not glue.** -/
theorem galileoOn_circle_not_glues :
    ¬ (galileoOn (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal GluingModels.galileoOn_circle_not_minimal

/-- **Galileo's spacetime `ℝ^{n+1}` does not glue**, for `n ≥ 1` (DEC-167). -/
theorem galileo_not_glues (n : ℕ) (hn : 1 ≤ n) : ¬ (galileo n).Glues :=
  GluingModels.galileo_not_hereditary n hn

/-! ### It glues, when the space is a point -/

/-- **Galileo's spacetime with a point as space glues hereditarily** (`n = 0` in
`ex:causalities_lines` item 4): a chronological relation runs along the time segment, which a
subdivision cuts into steps inside the members of the cover. -/
theorem GluingModels.galileoOn_point_hereditary [Subsingleton X] : ∀ W : Opens (ℝ × X), (galileoOn X).AbsolutelyMinimalOn W := by
  intro W S hS V hV
  -- the chronological half
  have hlt : ∀ p q : ℝ × X, (galileoOn X).lt V p q →
      TransGen (fun a b => ∃ O ∈ S, (galileoOn X).lt (V ⊓ O) a b) p q := by
    rintro p q ⟨hpV, hpq, hqc⟩
    let φ : ℝ → ℝ × X := fun s => (s, p.2)
    have hφ : Continuous φ := continuous_id.prodMk continuous_const
    have hseg := Causal.GluingModels.galileo_point_segment hqc
    have hsegV : ∀ s ∈ Icc p.1 q.1, φ s ∈ (V : Set (ℝ × X)) := fun s hs =>
      connectedComponentIn_subset _ _ (hseg s hs)
    have hcover : Icc p.1 q.1 ⊆ ⋃ i : S, φ ⁻¹' ((V ⊓ i.1 : Opens (ℝ × X)) : Set (ℝ × X)) := by
      intro s hs
      obtain ⟨O, hO, hsO⟩ := hS (φ s) (hV (hsegV s hs))
      exact mem_iUnion.2 ⟨⟨O, hO⟩, ⟨hsegV s hs, hsO⟩⟩
    obtain ⟨t, ht0, hmono, ⟨m, hm⟩, -, hsub⟩ := exists_subdivision_Icc hpq.le
      (fun i : S => (V ⊓ i.1).isOpen.preimage hφ) hcover
    have key : ∀ n, ReflTransGen (fun a b => ∃ O ∈ S, (galileoOn X).lt (V ⊓ O) a b) p (φ (t n)) := by
      intro n
      induction n with
      | zero =>
        have : φ (t 0) = p := Prod.ext (by simp [φ, ht0]) rfl
        rw [this]
      | succ n ih =>
        obtain ⟨i, hi⟩ := hsub n
        rcases (hmono (Nat.le_succ n)).eq_or_lt with heq | hlt'
        · rwa [← heq]
        refine ih.tail ⟨i.1, i.2, hi ⟨le_rfl, hlt'.le⟩, hlt', ?_⟩
        have hT : IsPreconnected (φ '' Icc (t n) (t (n + 1))) :=
          isPreconnected_Icc.image _ hφ.continuousOn
        exact hT.subset_connectedComponentIn ⟨t n, ⟨le_rfl, hlt'.le⟩, rfl⟩
          (by rintro _ ⟨r, hr, rfl⟩; exact hi hr) ⟨t (n + 1), ⟨hlt'.le, le_rfl⟩, rfl⟩
    have hend : φ (t m) = q := Prod.ext (by simp [φ, hm m le_rfl]) (Subsingleton.elim _ _)
    have hpq' := key m
    rw [hend] at hpq'
    rcases reflTransGen_iff_eq_or_transGen.1 hpq' with h | h
    · exact absurd (congrArg Prod.fst h) (ne_of_gt hpq)
    · exact h
  intro x y
  refine ⟨fun hxy => ?_, hlt x y⟩
  rcases hxy with h | ⟨rfl, hx⟩
  · exact TransGen.mono (fun a b ⟨O, hO, hab⟩ => ⟨O, hO, Or.inl hab⟩) (hlt x y h)
  · obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
    exact TransGen.single ⟨O, hO, Or.inr ⟨rfl, hx, hxO⟩⟩

/-- Galileo's spacetime `ℝ^{0+1}` glues hereditarily. -/
theorem GluingModels.galileo_zero_hereditary : ∀ W, (galileo 0).AbsolutelyMinimalOn W :=
  GluingModels.galileoOn_point_hereditary

/-- **Galileo's spacetime with a point as space glues.** -/
theorem galileoOn_glues_of_subsingleton [Subsingleton X] : (galileoOn X).Glues :=
  GluingModels.galileoOn_point_hereditary

/-- For `n = 0` Galileo's spacetime `ℝ^{0+1}` glues. -/
theorem galileo_zero_glues : (galileo 0).Glues := GluingModels.galileo_zero_hereditary

variable (X) in
/-- **Galileo's spacetime with a point as space, a causality**: `galileoOn X`, which has an open
chronology and glues (`galileoOn_glues_of_subsingleton`, the value of the gluing field of DEC-167). -/
def galileoPoint [Subsingleton X] [LocallyConnectedSpace (ℝ × X)] : Causality (ℝ × X) where
  toPrecausality := galileoOn X
  le_of_lt := (galileoOn_openChronology X).le_of_lt
  isOpen_lt_right := (galileoOn_openChronology X).isOpen_lt_right
  isOpen_lt_left := (galileoOn_openChronology X).isOpen_lt_left

@[simp] theorem galileoPoint_toPrecausality [Subsingleton X] [LocallyConnectedSpace (ℝ × X)] :
    (galileoPoint X).toPrecausality = galileoOn X := rfl

/-- With a point as space it is strongly causal. -/
theorem galileoPoint_stronglyCausal [Subsingleton X] [LocallyConnectedSpace (ℝ × X)] :
    (galileoPoint X).StronglyCausal :=
  galileoOn_stronglyCausal_of_subsingleton (X := X)

/-- **The exact condition**: Galileo's spacetime `ℝ^{n+1}` glues iff `n = 0`. -/
theorem galileo_glues_iff (n : ℕ) : (galileo n).Glues ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact galileo_not_glues n (Nat.one_le_iff_ne_zero.2 hn) h
  · rintro rfl
    exact galileo_zero_glues

/-- **The conjoined witness, for precausalities**: for `n ≥ 1` Galileo's spacetime `ℝ^{n+1}` has an
open chronology, is causal, is not strongly causal, and does not glue. -/
theorem galileo_separates (n : ℕ) (hn : 1 ≤ n) :
    (galileo n).OpenChronology ∧ (galileo n).IsCausal ∧ ¬ (galileo n).StronglyCausal ∧
      ¬ (galileo n).Glues :=
  ⟨galileo_openChronology n, galileoOn_isCausal, galileo_not_stronglyCausal n hn,
    galileo_not_glues n hn⟩

end NoGluing

end Causal
