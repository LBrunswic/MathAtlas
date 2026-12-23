import Causal.FlrwType
import Causal.CurveComponents
import Causal.PushoutCausal
import Causal.LocateExtension
import Causal.PlainNotArc

/-!
# The past boundary chart obstruction for two causalities, one on `W` and one on the chart

Programme target `T-abs-boundary-chart-two-causalities` (`programme/roadmap.toml`; layer 1). No
label is marked: Sbierski 2312.07443 is not ledgered. It is the obstruction of `Causal.FlrwType`
(the abstract step of his Thm 1.5) with one causality `C` read on the open `W` (his `ι(M)`) and
another, `C'`, read on the chart `Ũ`. No causality of the extension restricting to both is asked, so
no time orientation of it.

* **`T-abs-boundary-chart-two-causalities/1-agreement`** — `Causality.ChronologyAgreesOn C C' V`:
  the same `≪_U` for every open `U ≤ V`; `≤` is not compared.
* **`T-abs-boundary-chart-two-causalities/2-theorem`** —
  `Causality.not_pastBoundaryChartData_of_agreesOn`. The hypotheses on `C`, `W` are those of
  `Causality.not_pastBoundaryChart_of_flrwType`; `d` is a past boundary chart of `W` for `C'`, with
  inside `V`. Two conditions are asked: the chronologies agree in `V`, and `V` is future closed for
  `C` in `W ⊓ Ũ`. Time reversal: `not_futureBoundaryChartData_of_agreesOn`.
* **`T-abs-boundary-chart-two-causalities/3-agreement-alone`** — the second condition follows from an
  agreement on an open `A` that contains `closure V ∩ W ∩ Ũ`
  (`ChronologyAgreesOn.Iplus_subset_inside`, `not_pastBoundaryChartData_of_agreesOn_closure`). When
  `V` is relatively closed in `W ∩ Ũ`, `A = V` serves: the agreement on `V` alone is enough. It is so
  when the frontier of `V` in `Ũ` misses `W`, which is Sbierski's (2.3)
  (`not_pastBoundaryChartData_of_frontier`).
* **`T-abs-boundary-chart-two-causalities/4-special-case`** — the statement of
  `not_pastBoundaryChart_of_flrwType`, derived as the case `C' = C` (an `example`).
* **`T-abs-boundary-chart-two-causalities/5-extension`** —
  `not_pastBoundaryChartData_of_isOpenEmbedding`: for an open embedding `ι : N → M` of a spacetime,
  with no causality of `M` related to that of `N` but `C'` in the inside;
  `not_pastBoundaryChartData_of_isOpenEmbedding_of_frontier` with (2.3) as the second condition.
* **`T-abs-boundary-chart-two-causalities/6-instance`** — `flippedPlane_instance`: a chart with
  both conditions, for two causalities that no single one restricts to.
* **`T-abs-boundary-chart-two-causalities/7-inside-alone`** — `offWalls_confinement_fails`: for a
  general chart, the agreement on `V` alone does not give step (b), the confinement.

> The time orientation on Ũ is fixed by stipulating that ∂0 is future directed. This agrees with
> the induced time orientation of M below the graph of f .
> (`references/sbierski/text/sbierski2023c.txt`, after Proposition 2.1)

## Hypothesis checklist

| `Causality.not_pastBoundaryChart_of_flrwType` | here |
|---|---|
| `M` T2, second countable | ✓ carried |
| one causality `C` on `M` | ⚠ weakened: `C` on `W`, `C'` on `Ũ`, with the two conditions above |
| `W` causally arc-connected, future one-connected, `≤_W` antisymmetric, (A), (B) | ✓ carried, for `C` |
| `C.PastBoundaryChart W Ũ p` | ✓ carried, for `C'`; as data, since the conditions name the inside |

## SCOPE (disclosed)

* That a `C⁰` extension gives the data and the two conditions is not proved here (layer 3): the agreement
  is the equality of the metrics on `V` with the orientation of his Prop 2.1, and the second condition is (2.3). `C'`
  asks a time orientation of `Ũ`, none of the extension.
* `C` and `C'` are terms of `Causality M`, but `C` is read on the opens of `W` and `C'` on those of
  `Ũ`. The embedding form carries `C` by `N`, not by `M`.
* The predicate `PastBoundaryChart` is used as it is; whether it is the notion of record (OQ-159)
  and how an extension is oriented (OQ-115) are not answered.
* Sbierski's (2.3) puts the graph of `f`, the frontier of `V` in `Ũ`, in the boundary of `ι(M)`, so
  off `W`: for his charts `V` is relatively closed in `W ∩ Ũ`. `PastBoundaryChartData` has no field
  that says it.
* `flippedPlane_instance` has the chart and the two conditions, not (A) and (B) for its `W`: by the
  theorem all the hypotheses never hold together. `Causal.FlrwType` has those on `W` on a witness.
* `offWalls_confinement_fails` refutes the proof's step (b), not the theorem, under the agreement
  on `V` alone: (A) and (B) are not claimed for its `W`. That the theorem itself fails then is argued by
  hand and not formalized: `W = (0, ∞) × [-4, 4]` in `ℝ × [-4, 4]` with `(t, x) ≪ (t', x')` for
  `|x' - x| < log (t'/t)`, which has (A) and (B), and for `C'` the same chronology, every curve with
  increasing `t` being allowed where `t ≤ 0`, cut along two walls `{|x| = 1, 0 ≤ t ≤ h}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Function TopologicalSpace Topology Filter Relation

universe u v

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C C' : Causality M} {V W Ũ : Opens M} {p : M}

/-! ## The agreement -/

/-- **`C` and `C'` have the same chronology in `V`**: the same `≪_U` for every open `U ≤ V`. The
causal relations are not compared. -/
def ChronologyAgreesOn (C C' : Causality M) (V : Opens M) : Prop :=
  ∀ U : Opens M, U ≤ V → ∀ x y : M, C.lt U x y ↔ C'.lt U x y

theorem ChronologyAgreesOn.refl (C : Causality M) (V : Opens M) : C.ChronologyAgreesOn C V :=
  fun _ _ _ _ => Iff.rfl

theorem ChronologyAgreesOn.symm (h : C.ChronologyAgreesOn C' V) : C'.ChronologyAgreesOn C V :=
  fun U hU x y => (h U hU x y).symm

theorem ChronologyAgreesOn.mono (h : C.ChronologyAgreesOn C' V) (hW : W ≤ V) :
    C.ChronologyAgreesOn C' W := fun U hU => h U (hU.trans hW)

theorem ChronologyAgreesOn.dual (h : C.ChronologyAgreesOn C' V) :
    C.dual.ChronologyAgreesOn C'.dual V := fun U hU x y => h U hU y x

/-- The chronal curves of `V` are the same for two causalities with the same chronology in `V`. -/
theorem ChronologyAgreesOn.chronalCurveOn (h : C.ChronologyAgreesOn C' V) {c : ℝ → M} {a b : ℝ}
    (hc : C.ChronalCurveOn V c a b) : C'.ChronalCurveOn V c a b :=
  curveOn_of_rel_imp (fun N hN x y => (h N hN x y).1) hc

/-- **The inside is future closed for `C` too**, under the agreement on a neighbourhood `A` of the
closure of `V` in `W ⊓ Ũ`: a chronal curve of `C` in `W ⊓ Ũ` that starts in `V` is, up to its first
exit from `V`, a curve of `A`, so a chronal curve of `C'` in `Ũ`, which does not leave `V`. The case
`A = V` is that of an inside relatively closed in `W ⊓ Ũ`. -/
theorem ChronologyAgreesOn.Iplus_subset_inside (hcac : C.CausallyArcConnectedOn W) {A : Opens M}
    (hagree : C.ChronologyAgreesOn C' A) (hA : closure (V : Set M) ∩ W ∩ Ũ ⊆ A)
    (hfut : ∀ x ∈ V, C'.Iplus Ũ {x} ⊆ V) :
    ∀ x ∈ V, C.Iplus (W ⊓ Ũ) {x} ⊆ V := by
  intro x hx y hxy
  by_contra hyV
  obtain ⟨c, hc, hc0, hc1⟩ :=
    ((hcac (W ⊓ Ũ) inf_le_left x y).2).1 (Precausality.mem_Iplus_singleton.1 hxy)
  obtain ⟨γ, hγ, hγV, hγ1, hγ0⟩ := ChronalCurveOn.exists_firstExit (O := (V : Set M)) hc V.isOpen
    (by rw [hc0]; exact hx) (by rw [hc1]; exact hyV)
  have hcont : ContinuousWithinAt γ (Ico 0 1) 1 :=
    ((CurveOn.continuousOn C.isRelFamily_lt hγ) 1 (right_mem_Icc.2 zero_le_one)).mono
      Ico_subset_Icc_self
  have hcl : γ 1 ∈ closure (V : Set M) :=
    hcont.mem_closure (by rw [closure_Ico zero_ne_one]; exact right_mem_Icc.2 zero_le_one) hγV
  have hγA : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A ⊓ Ũ := by
    intro t ht
    have h1 := hγ.mem t ht
    refine ⟨hA ⟨⟨?_, h1.1⟩, h1.2⟩, h1.2⟩
    rcases ht.2.eq_or_lt with rfl | h
    · exact hcl
    · exact subset_closure (hγV t ⟨ht.1, h⟩)
  have h1 : C.ChronalCurveOn (A ⊓ Ũ) γ 0 1 := by
    have : C.ChronalCurveOn (W ⊓ Ũ ⊓ (A ⊓ Ũ)) γ 0 1 :=
      CurveOn.restrict hγ le_rfl le_rfl inf_le_left fun t ht => ⟨hγ.mem t ht, hγA t ht⟩
    exact CurveOn.mono_opens C.isRelFamily_lt this inf_le_right
  have h2 : C'.lt Ũ (γ 0) (γ 1) := C'.lt_mono inf_le_right
    (((hagree.mono inf_le_left).chronalCurveOn h1).lt_of_lt le_rfl zero_lt_one le_rfl)
  exact hγ1 (hfut _ (hγV 0 ⟨le_rfl, zero_lt_one⟩) (Precausality.mem_Iplus_singleton.2 h2))

/-! ## Congruence of the hypotheses on `W` -/

/-- Causal arc-connectedness of `W` reads the relations of the open subsets of `W` only. -/
theorem causallyArcConnectedOn_congr {D : Causality M}
    (h : ∀ U : Opens M, U ≤ W → ∀ x y, (C.le U x y ↔ D.le U x y) ∧ (C.lt U x y ↔ D.lt U x y))
    (hC : C.CausallyArcConnectedOn W) : D.CausallyArcConnectedOn W := by
  intro U hU p q
  have hle : ∀ c : ℝ → M, D.CausalCurveOn U c 0 1 ↔ C.CausalCurveOn U c 0 1 := fun c =>
    ⟨curveOn_of_rel_imp fun N hN x y => (h N (hN.trans hU) x y).1.2,
      curveOn_of_rel_imp fun N hN x y => (h N (hN.trans hU) x y).1.1⟩
  have hlt : ∀ c : ℝ → M, D.ChronalCurveOn U c 0 1 ↔ C.ChronalCurveOn U c 0 1 := fun c =>
    ⟨curveOn_of_rel_imp fun N hN x y => (h N (hN.trans hU) x y).2.2,
      curveOn_of_rel_imp fun N hN x y => (h N (hN.trans hU) x y).2.1⟩
  simp only [hle, hlt, ← (h U hU p q).1, ← (h U hU p q).2]
  exact hC U hU p q

/-- Future one-connectedness of `W` reads the chronology of the open subsets of `W` only. -/
theorem futureOneConnectedOn_congr_of_agreesOn {D : Causality M} (h : C.ChronologyAgreesOn D W)
    (hC : C.FutureOneConnectedOn W) : D.FutureOneConnectedOn W := by
  intro p q γ₀ γ₁ h₀ hp₀ hq₀ h₁ hp₁ hq₁
  obtain ⟨Γ, hΓ⟩ := hC p q γ₀ γ₁ (h.symm.chronalCurveOn h₀) hp₀ hq₀ (h.symm.chronalCurveOn h₁)
    hp₁ hq₁
  exact ⟨Γ, hΓ.continuousOn, fun t ht => h.chronalCurveOn (hΓ.chronalCurveOn t ht), hΓ.fix_zero,
    hΓ.fix_one, hΓ.eqOn_zero, hΓ.eqOn_one⟩

/-! ## A curve entering `W` from outside, for the causality of `W` alone -/

/-- **A curve of `W` over `(0, s]` with a limit off `W` at `0` is past-inextensible in `W`**, on a
Hausdorff space. Only `C` on `W` is read: the curve is not asked to be one of `C` near `0`. -/
theorem pastInextensible_Ioc_of_continuousWithinAt [T2Space M] {c : ℝ → M} {s : ℝ} (hs : 0 < s)
    (hc : C.CausalCurveIn W (Ioc 0 s) c) (hcont : ContinuousWithinAt c (Ioc 0 s) 0)
    (h0 : c 0 ∉ W) : C.PastInextensible W (Ioc 0 s) c := by
  have hrev : C.dual.CausalCurveIn W (Ico (-s) 0) (fun t => c (-t)) := by
    have := hc.reverse
    rwa [neg_Ioc, neg_zero] at this
  have hlim : Tendsto (fun t => c (-t)) (𝓝[<] (0 : ℝ)) (𝓝 (c 0)) := by
    rw [← nhdsWithin_Ico_eq_nhdsLT (show -s < 0 by linarith)]
    refine hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg (G := ℝ)).tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := futureInextensible_of_forall_not_tendsto hrev (isLUB_Ico (by linarith))
    (fun h => lt_irrefl _ h.2) (forall_not_tendsto_of_tendsto_notMem hlim h0)
  have h' := dual_futureInextensible_Ico_iff.1 h
  simpa only [neg_neg, neg_zero] using h'

namespace PastBoundaryChartData

/-- **Step (a) for two causalities**: a chronal curve `c` of `C'` in `Ũ` over `[0, 1]`, off `W` at
`0` and in the inside `V` on `(0, s]`, is over `(0, s]` a past-inextensible curve of `W` for `C`,
chronal on its segments. -/
theorem pastInextensible_of_agreesOn [T2Space M] (d : C'.PastBoundaryChartData W Ũ p)
    (hagree : C.ChronologyAgreesOn C' d.inside) {c : ℝ → M} (hc : C'.ChronalCurveOn Ũ c 0 1)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hmem : ∀ t ∈ Ioc (0 : ℝ) s, c t ∈ d.inside)
    (h0 : c 0 ∉ W) :
    C.PastInextensible W (Ioc 0 s) c ∧
      ∀ a ∈ Ioc (0 : ℝ) s, ∀ b ∈ Ioc (0 : ℝ) s, C.ChronalCurveOn W c a b := by
  have hchr : ∀ a ∈ Ioc (0 : ℝ) s, ∀ b ∈ Ioc (0 : ℝ) s, C.ChronalCurveOn W c a b := by
    intro a ha b hb
    have h1 : C'.ChronalCurveOn d.inside c a b :=
      CurveOn.restrict hc ha.1.le (hb.2.trans hs.2) (d.inside_le.trans inf_le_right)
        fun t ht => hmem t ⟨ha.1.trans_le ht.1, ht.2.trans hb.2⟩
    exact CurveOn.mono_opens C.isRelFamily_lt (hagree.symm.chronalCurveOn h1)
      (d.inside_le.trans inf_le_left)
  refine ⟨pastInextensible_Ioc_of_continuousWithinAt hs.1
    ⟨⟨s, hs.1, le_rfl⟩, ordConnected_Ioc, fun a ha b hb => (hchr a ha b hb).causalCurveOn⟩ ?_ h0,
    hchr⟩
  exact ((CurveOn.continuousOn C'.isRelFamily_lt hc) 0 (left_mem_Icc.2 zero_le_one)).mono
    fun t ht => ⟨ht.1.le, ht.2.trans hs.2⟩

/-- A relation of `C` in `W ⊓ Ũ` from a point of the inside is one of `C'` in the inside. -/
theorem lt_inside_of_lt_inf (d : C'.PastBoundaryChartData W Ũ p)
    (hcac : C.CausallyArcConnectedOn W) (hagree : C.ChronologyAgreesOn C' d.inside)
    (hclosed : ∀ x ∈ d.inside, C.Iplus (W ⊓ Ũ) {x} ⊆ d.inside) {x y : M} (hx : x ∈ d.inside)
    (hxy : C.lt (W ⊓ Ũ) x y) : C'.lt d.inside x y := by
  obtain ⟨c, hc, hc0, hc1⟩ := ((hcac (W ⊓ Ũ) inf_le_left x y).2).1 hxy
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ d.inside := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hc0]; exact hx
    · refine hclosed x hx (Precausality.mem_Iplus_singleton.2 ?_)
      rw [← hc0]
      exact hc.lt_of_lt le_rfl h ht.2
  rw [← hc0, ← hc1]
  exact (hagree.chronalCurveOn (CurveOn.restrict hc le_rfl le_rfl d.inside_le hmem)).lt_of_lt
    le_rfl zero_lt_one le_rfl

/-- **Step (b), (4.2)'s `⊆`, for two causalities**: for `0 < s < s₀`, the diamond of `C` in `W` from
`γ̃ s` to `γ̃ s₀` lies in the chart diamond of `C'` at `p`. The confinement
`Iplus_inter_Iminus_subset_inf_of_futureOneConnectedOn` is applied to `C` read in `W`
(`Causality.relativeTo`): its diamond in `Ũ` is that of `C` in `W ⊓ Ũ`, which lies in the inside. -/
theorem Iplus_inter_Iminus_subset_of_agreesOn (d : C'.PastBoundaryChartData W Ũ p)
    (hcac : C.CausallyArcConnectedOn W) (hfoc : C.FutureOneConnectedOn W)
    (hagree : C.ChronologyAgreesOn C' d.inside)
    (hclosed : ∀ x ∈ d.inside, C.Iplus (W ⊓ Ũ) {x} ⊆ d.inside) {s : ℝ} (hs : s ∈ Ioo 0 d.s₀) :
    C.Iplus W {d.curve s} ∩ C.Iminus W {d.curve d.s₀} ⊆
      C'.Iplus Ũ {p} ∩ C'.Iminus Ũ {d.curve d.s₀} := by
  have hs₀ := d.s₀_mem
  have hVŨ : d.inside ≤ Ũ := d.inside_le.trans inf_le_right
  have hxV : d.curve s ∈ d.inside := d.curve_mem s ⟨hs.1, (hs.2.trans hs₀.2).le⟩
  have hps : C'.lt Ũ p (d.curve s) := by
    have := d.chronalCurveOn.lt_of_lt le_rfl hs.1 (hs.2.trans hs₀.2).le
    rwa [d.curve_zero] at this
  -- the diamond of `C` in `W ⊓ Ũ` lies in the chart diamond
  have hkey : C.Iplus (W ⊓ Ũ) {d.curve s} ∩ C.Iminus (W ⊓ Ũ) {d.curve d.s₀} ⊆
      C'.Iplus Ũ {p} ∩ C'.Iminus Ũ {d.curve d.s₀} := by
    rintro z ⟨h1, h2⟩
    have h1' := d.lt_inside_of_lt_inf hcac hagree hclosed hxV
      (Precausality.mem_Iplus_singleton.1 h1)
    have h2' := d.lt_inside_of_lt_inf hcac hagree hclosed (C'.lt_mem_right h1')
      (Precausality.mem_Iminus_singleton.1 h2)
    exact ⟨Precausality.mem_Iplus_singleton.2 (C'.lt_trans hps (C'.lt_mono hVŨ h1')),
      Precausality.mem_Iminus_singleton.2 (C'.lt_mono hVŨ h2')⟩
  -- `C` read in `W`
  have hD : ∀ U : Opens M, U ≤ W → ∀ x y,
      (C.le U x y ↔ (C.relativeTo W).le U x y) ∧ (C.lt U x y ↔ (C.relativeTo W).lt U x y) :=
    fun U hU x y => ⟨(LocalCausality.extend_le_iff (L := C.restrict W) hU).symm,
      (LocalCausality.extend_lt_iff (L := C.restrict W) hU).symm⟩
  have hDagree : C.ChronologyAgreesOn (C.relativeTo W) W := fun U hU x y => (hD U hU x y).2
  -- `γ̃` on `[s, s₀]`, over `[0, 1]`
  have hseg : C.ChronalCurveOn W d.curve s d.s₀ :=
    CurveOn.mono_opens C.isRelFamily_lt (hagree.symm.chronalCurveOn
      (CurveOn.restrict d.chronalCurveOn hs.1.le hs₀.2.le hVŨ
        fun t ht => d.curve_mem t ⟨hs.1.trans_le ht.1, ht.2.trans hs₀.2.le⟩))
      (d.inside_le.trans inf_le_left)
  have hc : (C.relativeTo W).ChronalCurveOn W (fun t => d.curve ((d.s₀ - s) * t + s)) 0 1 := by
    refine CurveOn.comp_affine (sub_pos.2 hs.2) ?_
    rw [mul_zero, zero_add, mul_one, sub_add_cancel]
    exact hDagree.chronalCurveOn hseg
  have hmaps : MapsTo (fun t => d.curve ((d.s₀ - s) * t + s)) (Icc 0 1) Ũ := fun t ht =>
    d.chronalCurveOn.mem _ ⟨by nlinarith [ht.1, hs.1, hs.2], by nlinarith [ht.2, hs₀.2, hs.2]⟩
  have hcl : closure ((C.relativeTo W).Iplus Ũ {d.curve s} ∩
      (C.relativeTo W).Iminus Ũ {d.curve d.s₀}) ⊆ Ũ := by
    refine (closure_mono ?_).trans d.closure_subset
    rintro z ⟨h1, h2⟩
    have h1' : C.lt (Ũ ⊓ W) (d.curve s) z := Precausality.mem_Iplus_singleton.1 h1
    have h2' : C.lt (Ũ ⊓ W) z (d.curve d.s₀) := Precausality.mem_Iminus_singleton.1 h2
    rw [inf_comm] at h1' h2'
    exact hkey ⟨Precausality.mem_Iplus_singleton.2 h1', Precausality.mem_Iminus_singleton.2 h2'⟩
  rintro z ⟨h1, h2⟩
  have h1' := (hD W le_rfl _ _).2.1 (Precausality.mem_Iplus_singleton.1 h1)
  have h2' := (hD W le_rfl _ _).2.1 (Precausality.mem_Iminus_singleton.1 h2)
  obtain ⟨h3, h4⟩ := Iplus_inter_Iminus_subset_inf_of_futureOneConnectedOn
    (causallyArcConnectedOn_congr hD hcac) (futureOneConnectedOn_congr_of_agreesOn hDagree hfoc)
    hc (by simp) (by simp) hmaps hcl
    ⟨Precausality.mem_Iplus_singleton.2 h1', Precausality.mem_Iminus_singleton.2 h2'⟩
  exact hkey ⟨Precausality.mem_Iplus_singleton.2
      ((hD _ inf_le_left _ _).2.2 (Precausality.mem_Iplus_singleton.1 h3)),
    Precausality.mem_Iminus_singleton.2
      ((hD _ inf_le_left _ _).2.2 (Precausality.mem_Iminus_singleton.1 h4))⟩

end PastBoundaryChartData

/-! ## The theorem -/

/-- **Sbierski 2312.07443 Thm 1.5, abstract, for two causalities.** `M` is T2 and second countable.
`C` is read on the open `W` only: causally arc-connected, future one-connected, `≤_W`
antisymmetric, with (A) and (B) of `not_pastBoundaryChart_of_flrwType`. `C'` is read on `Ũ` only.
Then no past boundary chart `d` of `W` for `C'` at `p`, with inside `V`, satisfies both

* the two causalities have the same chronology in `V`;
* `V` is future closed for `C` in `W ⊓ Ũ`.

The second holds when the agreement reaches the closure of `V` in `W ⊓ Ũ`
(`ChronologyAgreesOn.Iplus_subset_inside`), so when `V` is relatively closed there. No causality of
`M` restricting to both is asked. -/
theorem not_pastBoundaryChartData_of_agreesOn [T2Space M] [SecondCountableTopology M]
    (hcac : C.CausallyArcConnectedOn W) (hfoc : C.FutureOneConnectedOn W)
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y)
    (hA : ∀ (I : Set ℝ) (γ : ℝ → M), C.PastInextensible W I γ →
      (∀ a ∈ I, ∀ b ∈ I, C.ChronalCurveOn W γ a b) → ⋃ t ∈ I, C.Iplus W {γ t} = W)
    (hB : ∀ x ∈ W, ∃ S : Set M, C.IsCauchySurfaceOn W S ∧ S ⊆ C.Iminus W {x})
    (d : C'.PastBoundaryChartData W Ũ p) (hagree : C.ChronologyAgreesOn C' d.inside)
    (hclosed : ∀ x ∈ d.inside, C.Iplus (W ⊓ Ũ) {x} ⊆ d.inside) : False := by
  have hs₀ := d.s₀_mem
  have hVW : d.inside ≤ W := d.inside_le.trans inf_le_left
  have hyV : d.curve d.s₀ ∈ d.inside := d.curve_mem _ ⟨hs₀.1, hs₀.2.le⟩
  -- (4.3): `I⁻(γ̃ s₀, W)` lies in the chart diamond
  have hdiam : C.Iminus W {d.curve d.s₀} ⊆ C'.Iplus Ũ {p} ∩ C'.Iminus Ũ {d.curve d.s₀} := by
    intro x hx
    have hhalf : d.s₀ / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    obtain ⟨hinex, hchr⟩ := d.pastInextensible_of_agreesOn hagree d.chronalCurveOn hhalf
      (fun t ht => d.curve_mem t ⟨ht.1, ht.2.trans hhalf.2⟩)
      (by rw [d.curve_zero]; exact d.not_mem)
    have hxW : x ∈ (W : Set M) := Precausality.Iminus_subset_carrier hx
    rw [← hA _ _ hinex hchr] at hxW
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxW
    exact d.Iplus_inter_Iminus_subset_of_agreesOn hcac hfoc hagree hclosed
      ⟨ht.1, by linarith [ht.2, hs₀.1]⟩ ⟨hxt, hx⟩
  obtain ⟨S, hS, hSy⟩ := hB _ (hVW hyV)
  have hSK : S ⊆ closure (C'.Iplus Ũ {p} ∩ C'.Iminus Ũ {d.curve d.s₀}) :=
    (hSy.trans hdiam).trans subset_closure
  -- (vi): a curve `σ` avoiding that compact set, past-inextensible in `W` for `C`
  obtain ⟨σ, hσ, hσ0, hσmem, hσ1⟩ := d.avoid _ d.isCompact_closure d.closure_subset
  have hσinex : C.PastInextensible W (Ioc 0 1) σ :=
    (d.pastInextensible_of_agreesOn hagree hσ ⟨zero_lt_one, le_rfl⟩
      (fun t ht => (hσmem t ht).1) hσ0).1
  obtain ⟨x₀, hx₀⟩ : S.Nonempty := by
    obtain ⟨J, Z, hZ, -⟩ := exists_inextensible_of_t1_secondCountable hσinex.1
    obtain ⟨x, ⟨-, hxS⟩, -⟩ := hS J Z hZ
    exact ⟨x, hxS⟩
  have hy1 : C.lt W (d.curve d.s₀) (σ 1) := by
    have h1 : C'.lt Ũ (d.curve d.s₀) (σ 1) :=
      C'.lt_trans (d.chronalCurveOn.lt_of_lt hs₀.1.le hs₀.2 le_rfl) hσ1
    exact C.lt_mono hVW ((hagree _ le_rfl _ _).2 (Precausality.mem_Iplus_singleton.1
      (d.futureClosed _ hyV (Precausality.mem_Iplus_singleton.2 h1))))
  obtain ⟨t, ht, htS⟩ := hσinex.exists_mem_of_mem_Iplus hS hcac hcaus
    ⟨1, ⟨zero_lt_one, le_rfl⟩, x₀, hx₀,
      C.lt_trans (Precausality.mem_Iminus_singleton.1 (hSy hx₀)) hy1⟩
  exact (hσmem t ht).2 (hSK htS)

/-- **The form of the target**: `C` and `C'` have the same chronology in an open `A` that contains
the inside and its closure in `W ∩ Ũ`. -/
theorem not_pastBoundaryChartData_of_agreesOn_closure [T2Space M] [SecondCountableTopology M]
    (hcac : C.CausallyArcConnectedOn W) (hfoc : C.FutureOneConnectedOn W)
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y)
    (hA : ∀ (I : Set ℝ) (γ : ℝ → M), C.PastInextensible W I γ →
      (∀ a ∈ I, ∀ b ∈ I, C.ChronalCurveOn W γ a b) → ⋃ t ∈ I, C.Iplus W {γ t} = W)
    (hB : ∀ x ∈ W, ∃ S : Set M, C.IsCauchySurfaceOn W S ∧ S ⊆ C.Iminus W {x})
    (d : C'.PastBoundaryChartData W Ũ p) {A : Opens M} (hagree : C.ChronologyAgreesOn C' A)
    (hcl : closure (d.inside : Set M) ∩ W ∩ Ũ ⊆ A) : False := by
  have hVA : d.inside ≤ A := fun x hx =>
    hcl ⟨⟨subset_closure hx, (d.inside_le hx).1⟩, (d.inside_le hx).2⟩
  exact not_pastBoundaryChartData_of_agreesOn hcac hfoc hcaus hA hB d (hagree.mono hVA)
    (hagree.Iplus_subset_inside hcac hcl
      (fun x hx => (d.futureClosed x hx).trans Precausality.Iplus_subset_carrier))

/-- **With Sbierski's (2.3)**: the frontier of the inside in `Ũ` misses `W` (the graph of `f` lies in the
boundary of `ι(M)`). Then the agreement of the chronologies in the inside is enough. -/
theorem not_pastBoundaryChartData_of_frontier [T2Space M] [SecondCountableTopology M]
    (hcac : C.CausallyArcConnectedOn W) (hfoc : C.FutureOneConnectedOn W)
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y)
    (hA : ∀ (I : Set ℝ) (γ : ℝ → M), C.PastInextensible W I γ →
      (∀ a ∈ I, ∀ b ∈ I, C.ChronalCurveOn W γ a b) → ⋃ t ∈ I, C.Iplus W {γ t} = W)
    (hB : ∀ x ∈ W, ∃ S : Set M, C.IsCauchySurfaceOn W S ∧ S ⊆ C.Iminus W {x})
    (d : C'.PastBoundaryChartData W Ũ p) (hagree : C.ChronologyAgreesOn C' d.inside)
    (hfr : ∀ x ∈ frontier (d.inside : Set M), x ∈ Ũ → x ∉ W) : False :=
  not_pastBoundaryChartData_of_agreesOn_closure hcac hfoc hcaus hA hB d hagree fun z hz => by
    by_contra h
    exact hfr z ⟨hz.1.1, by rwa [d.inside.isOpen.interior_eq]⟩ hz.2 hz.1.2

/-- **The theorem of `Causal.FlrwType` is the case `C' = C`**: the statement of
`Causality.not_pastBoundaryChart_of_flrwType`, derived from the one for two causalities. -/
example [T2Space M] [SecondCountableTopology M]
    (hcac : C.CausallyArcConnectedOn W) (hfoc : C.FutureOneConnectedOn W)
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y)
    (hA : ∀ (I : Set ℝ) (γ : ℝ → M), C.PastInextensible W I γ →
      (∀ a ∈ I, ∀ b ∈ I, C.ChronalCurveOn W γ a b) → ⋃ t ∈ I, C.Iplus W {γ t} = W)
    (hB : ∀ x ∈ W, ∃ S : Set M, C.IsCauchySurfaceOn W S ∧ S ⊆ C.Iminus W {x})
    (Ũ : Opens M) (p : M) : ¬ C.PastBoundaryChart W Ũ p := fun ⟨d⟩ =>
  not_pastBoundaryChartData_of_agreesOn hcac hfoc hcaus hA hB d (.refl C _) fun x hx =>
    ((Precausality.Iplus_mono_opens inf_le_right).trans (d.futureClosed x hx)).trans
      Precausality.Iplus_subset_carrier

/-- **The time reversal**: no future boundary chart (a past boundary chart of `C'.dual`), under (A)
and (B) reversed; the inside is past closed for `C` in `W ⊓ Ũ`. -/
theorem not_futureBoundaryChartData_of_agreesOn [T2Space M] [SecondCountableTopology M]
    (hcac : C.CausallyArcConnectedOn W) (hfoc : C.FutureOneConnectedOn W)
    (hcaus : ∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y)
    (hA : ∀ (I : Set ℝ) (γ : ℝ → M), C.FutureInextensible W I γ →
      (∀ a ∈ I, ∀ b ∈ I, C.ChronalCurveOn W γ a b) → ⋃ t ∈ I, C.Iminus W {γ t} = W)
    (hB : ∀ x ∈ W, ∃ S : Set M, C.IsCauchySurfaceOn W S ∧ S ⊆ C.Iplus W {x})
    (d : C'.dual.PastBoundaryChartData W Ũ p) (hagree : C.ChronologyAgreesOn C' d.inside)
    (hclosed : ∀ x ∈ d.inside, C.Iminus (W ⊓ Ũ) {x} ⊆ d.inside) : False := by
  refine not_pastBoundaryChartData_of_agreesOn (C := C.dual) (dual_causallyArcConnectedOn.2 hcac)
    (dual_futureOneConnectedOn.2 hfoc) (fun x y h1 h2 => hcaus h2 h1) ?_ ?_ d hagree.dual hclosed
  · intro I γ hγ hchr
    have h1 : C.FutureInextensible W (-I) (fun t => γ (-t)) := by
      have := (dual_pastInextensible_iff (C := C) (W := W) (I := -I) (c := fun t => γ (-t))).1
      simp only [neg_neg] at this
      exact this hγ
    have h2 : ∀ a ∈ -I, ∀ b ∈ -I, C.ChronalCurveOn W (fun t => γ (-t)) a b := fun a ha b hb =>
      CurveOn.neg (hchr (-b) hb (-a) ha)
    rw [← hA (-I) _ h1 h2]
    ext x
    simp only [mem_iUnion, exists_prop, Set.mem_neg]
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨-t, by rwa [neg_neg], by rw [neg_neg]; exact hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨-t, ht, hx⟩
  · intro x hx
    obtain ⟨S, hS, hSx⟩ := hB x hx
    exact ⟨S, dual_isCauchySurfaceOn.2 hS, hSx⟩

end Causality

/-! ## An extension with no causality on it -/

open Causality

section Embedding

variable {N : Type v} [TopologicalSpace N] {CN : Causality N} {ι : N → M}

/-- **An open embedding is an extension of spacetimes for the transported causality**: the one of
`N`, carried to `ι(N)` and extended by the diagonal. -/
theorem isSpacetimeExtension_pushLocal [Nonempty N] (hι : IsOpenEmbedding ι)
    (hne : range ι ≠ univ) : IsSpacetimeExtension CN (CN.pushLocal hι).extend ι where
  isOpenEmbedding := hι
  range_ne_univ := hne
  chartIso U hU x _ y _ := by
    have hle : chartImage (hι.toOpenPartialHomeomorph ι) U ≤
        (⟨range ι, hι.isOpen_range⟩ : Opens M) := by
      rintro _ ⟨z, -, rfl⟩
      exact ⟨z, rfl⟩
    have hpre : preimageOpens hι.continuous (chartImage (hι.toOpenPartialHomeomorph ι) U) = U := by
      ext z
      constructor
      · rintro ⟨w, ⟨-, hw⟩, hwz⟩
        rwa [← hι.injective hwz]
      · exact fun hz => ⟨z, ⟨hU hz, hz⟩, rfl⟩
    rw [LocalCausality.extend_le_iff hle, LocalCausality.extend_lt_iff hle]
    have h1 := CN.pushLocal_le_iff hι (U := chartImage (hι.toOpenPartialHomeomorph ι) U)
      (x := x) (y := y)
    have h2 := CN.pushLocal_lt_iff hι (U := chartImage (hι.toOpenPartialHomeomorph ι) U)
      (x := x) (y := y)
    rw [hpre] at h1 h2
    exact ⟨h1.symm, h2.symm⟩

/-- The transported causality has in `V ≤ ι(N)` the chronology of `C'` when that of `N` has it through
`ι`. -/
theorem pushLocal_extend_chronologyAgreesOn (hι : IsOpenEmbedding ι) {C' : Causality M} {V : Opens M}
    (hV : V ≤ (⟨range ι, hι.isOpen_range⟩ : Opens M))
    (hagree : ∀ U : Opens M, U ≤ V → ∀ x y : N,
      CN.lt (preimageOpens hι.continuous U) x y ↔ C'.lt U (ι x) (ι y)) :
    (CN.pushLocal hι).extend.ChronologyAgreesOn C' V := by
  intro U hU a b
  have hUr : U ≤ (⟨range ι, hι.isOpen_range⟩ : Opens M) := hU.trans hV
  rw [LocalCausality.extend_lt_iff hUr]
  constructor
  · rintro ⟨x, y, rfl, rfl, h⟩
    exact (hagree U hU x y).1 h
  · intro h
    obtain ⟨x, rfl⟩ := hUr (C'.lt_mem_left h)
    obtain ⟨y, rfl⟩ := hUr (C'.lt_mem_right h)
    exact ⟨x, y, rfl, rfl, (hagree U hU x y).2 h⟩

/-- **The theorem for an extension that carries no causality.** `ι : N → M` is an open embedding of a
spacetime `N`, causally arc-connected, future one-connected, causal, with (A) and (B); `C'` is a
causality that is read on the chart `Ũ` only. There is no past boundary chart of `ι(N)` for `C'`
whose inside `V` has, through `ι`, the chronology of `N`, and is future closed in `Ũ` for `N`. No
causality of `M` is asked to restrict to that of `N`. -/
theorem not_pastBoundaryChartData_of_isOpenEmbedding [T2Space M] [SecondCountableTopology M]
    (hι : IsOpenEmbedding ι) (hcac : CN.CausallyArcConnected)
    (hfoc : CN.FutureOneConnected) (hcaus : CN.IsCausal)
    (hA : ∀ (I : Set ℝ) (δ : ℝ → N), CN.PastInextensible ⊤ I δ →
      (∀ a ∈ I, ∀ b ∈ I, CN.ChronalCurveOn ⊤ δ a b) → ⋃ t ∈ I, CN.Iplus ⊤ {δ t} = univ)
    (hB : ∀ x : N, ∃ S : Set N, CN.IsCauchySurface S ∧ S ⊆ CN.Iminus ⊤ {x})
    {C' : Causality M} {Ũ : Opens M} {p : M}
    (d : C'.PastBoundaryChartData ⟨range ι, hι.isOpen_range⟩ Ũ p)
    (hagree : ∀ U : Opens M, U ≤ d.inside → ∀ x y : N,
      CN.lt (preimageOpens hι.continuous U) x y ↔ C'.lt U (ι x) (ι y))
    (hclosed : ∀ x y : N, ι x ∈ d.inside → CN.lt (preimageOpens hι.continuous Ũ) x y →
      ι y ∈ d.inside) : False := by
  have hne : range ι ≠ univ := fun h => d.not_mem (show p ∈ range ι from h ▸ mem_univ p)
  haveI : Nonempty N :=
    let ⟨x, _⟩ := (d.inside_le (d.curve_mem 1 ⟨zero_lt_one, le_rfl⟩)).1
    ⟨x⟩
  have hext := isSpacetimeExtension_pushLocal (CN := CN) hι hne
  refine not_pastBoundaryChartData_of_agreesOn (hext.causallyArcConnectedOn hcac)
    (hext.futureOneConnectedOn hfoc) (hext.le_antisymm_rangeOpens hcaus)
    (hext.iUnion_Iplus_eq_of_pastInextensible hA) (hext.exists_isCauchySurfaceOn_subset_Iminus hB)
    d (pushLocal_extend_chronologyAgreesOn hι (d.inside_le.trans inf_le_left) hagree) ?_
  · intro z hz b hzb
    have h := (LocalCausality.extend_lt_iff (L := CN.pushLocal hι) inf_le_left).1
      (Precausality.mem_Iplus_singleton.1 hzb)
    obtain ⟨x, y, rfl, rfl, h⟩ := h
    exact hclosed x y hz (CN.lt_mono
      (fun w (hw : ι w ∈ (⟨range ι, hι.isOpen_range⟩ ⊓ Ũ : Opens M)) => hw.2) h)

/-- **The same with Sbierski's (2.3)**, the form for a `C⁰` extension: the chronology of `C'` in the
inside is that of `N`, and the frontier of the inside in `Ũ` misses `ι(N)`. -/
theorem not_pastBoundaryChartData_of_isOpenEmbedding_of_frontier [T2Space M]
    [SecondCountableTopology M] (hι : IsOpenEmbedding ι) (hcac : CN.CausallyArcConnected)
    (hfoc : CN.FutureOneConnected) (hcaus : CN.IsCausal)
    (hA : ∀ (I : Set ℝ) (δ : ℝ → N), CN.PastInextensible ⊤ I δ →
      (∀ a ∈ I, ∀ b ∈ I, CN.ChronalCurveOn ⊤ δ a b) → ⋃ t ∈ I, CN.Iplus ⊤ {δ t} = univ)
    (hB : ∀ x : N, ∃ S : Set N, CN.IsCauchySurface S ∧ S ⊆ CN.Iminus ⊤ {x})
    {C' : Causality M} {Ũ : Opens M} {p : M}
    (d : C'.PastBoundaryChartData ⟨range ι, hι.isOpen_range⟩ Ũ p)
    (hagree : ∀ U : Opens M, U ≤ d.inside → ∀ x y : N,
      CN.lt (preimageOpens hι.continuous U) x y ↔ C'.lt U (ι x) (ι y))
    (hfr : ∀ x : N, ι x ∈ Ũ → ι x ∉ frontier (d.inside : Set M)) : False := by
  have hne : range ι ≠ univ := fun h => d.not_mem (show p ∈ range ι from h ▸ mem_univ p)
  haveI : Nonempty N :=
    let ⟨x, _⟩ := (d.inside_le (d.curve_mem 1 ⟨zero_lt_one, le_rfl⟩)).1
    ⟨x⟩
  have hext := isSpacetimeExtension_pushLocal (CN := CN) hι hne
  refine not_pastBoundaryChartData_of_frontier (hext.causallyArcConnectedOn hcac)
    (hext.futureOneConnectedOn hfoc) (hext.le_antisymm_rangeOpens hcaus)
    (hext.iUnion_Iplus_eq_of_pastInextensible hA) (hext.exists_isCauchySurfaceOn_subset_Iminus hB)
    d (pushLocal_extend_chronologyAgreesOn hι (d.inside_le.trans inf_le_left) hagree) ?_
  rintro _ hx hxŨ ⟨x, rfl⟩
  exact hfr x hxŨ hx

end Embedding

/-! ## Two constructions for the instances -/

namespace Causality

/-- **The chronology alone**: `≪` is that of `C`, and `x ≤_U y` iff `x ≪_U y` or `x = y ∈ U`. -/
def chronologyOnly (C : Causality M) : Causality M where
  le U x y := C.lt U x y ∨ (x = y ∧ x ∈ U)
  lt := C.lt
  le_mem_left h := h.elim C.lt_mem_left fun h => h.2
  le_mem_right h := h.elim C.lt_mem_right fun h => h.1 ▸ h.2
  lt_mem_left := C.lt_mem_left
  lt_mem_right := C.lt_mem_right
  le_refl hx := Or.inr ⟨rfl, hx⟩
  le_trans := by
    rintro U x y z (h₁ | ⟨rfl, -⟩) h₂
    · rcases h₂ with h₂ | ⟨rfl, -⟩
      · exact Or.inl (C.lt_trans h₁ h₂)
      · exact Or.inl h₁
    · exact h₂
  lt_trans := C.lt_trans
  le_mono hVU _ _ h := h.imp (C.lt_mono hVU) fun h => ⟨h.1, hVU h.2⟩
  lt_mono := C.lt_mono
  le_of_lt := Or.inl
  isOpen_lt_right := C.isOpen_lt_right
  isOpen_lt_left := C.isOpen_lt_left
  glues := by
    intro W S hS V hV x y
    have hlt := (C.glues W S hS V hV x y).2
    refine ⟨?_, hlt⟩
    rintro (h | ⟨rfl, hx⟩)
    · exact (hlt h).mono fun _ _ ⟨O, hO, h⟩ => ⟨O, hO, Or.inl h⟩
    · obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
      exact TransGen.single ⟨O, hO, Or.inr ⟨rfl, hx, hxO⟩⟩

theorem chronologyOnly_lt {C : Causality M} {U : Opens M} {x y : M} :
    C.chronologyOnly.lt U x y ↔ C.lt U x y := Iff.rfl

/-- `C₁` on the opens of `A` and `C₂` on those of `B`, `A` and `B` disjoint, and the diagonal. -/
def onDisjoint (C₁ C₂ : Causality M) {A B : Opens M} (hAB : ∀ x, x ∈ A → x ∉ B) :
    Causality M where
  le U x y := (x = y ∧ x ∈ U) ∨ C₁.le (U ⊓ A) x y ∨ C₂.le (U ⊓ B) x y
  lt U x y := C₁.lt (U ⊓ A) x y ∨ C₂.lt (U ⊓ B) x y
  le_mem_left := by
    rintro U x y (h | h | h)
    · exact h.2
    · exact (C₁.le_mem_left h).1
    · exact (C₂.le_mem_left h).1
  le_mem_right := by
    rintro U x y (⟨rfl, h⟩ | h | h)
    · exact h
    · exact (C₁.le_mem_right h).1
    · exact (C₂.le_mem_right h).1
  lt_mem_left := by
    rintro U x y (h | h)
    · exact (C₁.lt_mem_left h).1
    · exact (C₂.lt_mem_left h).1
  lt_mem_right := by
    rintro U x y (h | h)
    · exact (C₁.lt_mem_right h).1
    · exact (C₂.lt_mem_right h).1
  le_refl hx := Or.inl ⟨rfl, hx⟩
  le_trans := by
    rintro U x y z (⟨rfl, -⟩ | h₁ | h₁) h₂
    · exact h₂
    · rcases h₂ with ⟨rfl, -⟩ | h₂ | h₂
      · exact Or.inr (Or.inl h₁)
      · exact Or.inr (Or.inl (C₁.le_trans h₁ h₂))
      · exact absurd (C₂.le_mem_left h₂).2 (hAB _ (C₁.le_mem_right h₁).2)
    · rcases h₂ with ⟨rfl, -⟩ | h₂ | h₂
      · exact Or.inr (Or.inr h₁)
      · exact absurd (C₂.le_mem_right h₁).2 (hAB _ (C₁.le_mem_left h₂).2)
      · exact Or.inr (Or.inr (C₂.le_trans h₁ h₂))
  lt_trans := by
    rintro U x y z (h₁ | h₁) (h₂ | h₂)
    · exact Or.inl (C₁.lt_trans h₁ h₂)
    · exact absurd (C₂.lt_mem_left h₂).2 (hAB _ (C₁.lt_mem_right h₁).2)
    · exact absurd (C₂.lt_mem_right h₁).2 (hAB _ (C₁.lt_mem_left h₂).2)
    · exact Or.inr (C₂.lt_trans h₁ h₂)
  le_mono hVU _ _ h := h.imp (fun h => ⟨h.1, hVU h.2⟩)
    (Or.imp (C₁.le_mono (inf_le_inf_right _ hVU)) (C₂.le_mono (inf_le_inf_right _ hVU)))
  lt_mono hVU _ _ h :=
    h.imp (C₁.lt_mono (inf_le_inf_right _ hVU)) (C₂.lt_mono (inf_le_inf_right _ hVU))
  le_of_lt h := Or.inr (h.imp C₁.le_of_lt C₂.le_of_lt)
  isOpen_lt_right U x := (C₁.isOpen_lt_right _ x).union (C₂.isOpen_lt_right _ x)
  isOpen_lt_left U x := (C₁.isOpen_lt_left _ x).union (C₂.isOpen_lt_left _ x)
  glues := by
    intro W S hS V hV x y
    have h1 := C₁.glues W S hS (V ⊓ A) (inf_le_left.trans hV) x y
    have h2 := C₂.glues W S hS (V ⊓ B) (inf_le_left.trans hV) x y
    refine ⟨?_, ?_⟩
    · rintro (⟨rfl, hx⟩ | h | h)
      · obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
        exact TransGen.single ⟨O, hO, Or.inl ⟨rfl, hx, hxO⟩⟩
      · refine (h1.1 h).mono fun a b ⟨O, hO, h⟩ => ⟨O, hO, Or.inr (Or.inl ?_)⟩
        rwa [inf_right_comm] at h
      · refine (h2.1 h).mono fun a b ⟨O, hO, h⟩ => ⟨O, hO, Or.inr (Or.inr ?_)⟩
        rwa [inf_right_comm] at h
    · rintro (h | h)
      · refine (h1.2 h).mono fun a b ⟨O, hO, h⟩ => ⟨O, hO, Or.inl ?_⟩
        rwa [inf_right_comm] at h
      · refine (h2.2 h).mono fun a b ⟨O, hO, h⟩ => ⟨O, hO, Or.inr ?_⟩
        rwa [inf_right_comm] at h

theorem onDisjoint_lt {C₁ C₂ : Causality M} {A B : Opens M} (hAB : ∀ x, x ∈ A → x ∉ B)
    {U : Opens M} {x y : M} :
    (onDisjoint C₁ C₂ hAB).lt U x y ↔ C₁.lt (U ⊓ A) x y ∨ C₂.lt (U ⊓ B) x y := Iff.rfl

end Causality

/-! ## Charts on the plane -/

section Plane

/-- `ℝ^{1+1}`, coordinates `(t, x)`, with the chronology of `rationalJumpPlane` (chains of timelike
segments, `|Δx| < Δt`) and no other causal relation than the diagonal. -/
def chronalPlane : Causality (ℝ × ℝ) := rationalJumpPlane.chronologyOnly

theorem chronalPlane_lt {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} :
    chronalPlane.lt U x y ↔ TransGen (rationalJumpChronalStep U) x y := Iff.rfl

/-- The chart domain `(−3, 11) × (−5, 5)`. -/
def flrwBox : Opens (ℝ × ℝ) := ⟨Ioo (-3) 11 ×ˢ Ioo (-5) 5, isOpen_Ioo.prod isOpen_Ioo⟩

/-- The upper half-plane `{t > 0}`. -/
def upperHalf : Opens (ℝ × ℝ) := ⟨{z | 0 < z.1}, isOpen_lt continuous_const continuous_fst⟩

theorem convex_flrwBox : Convex ℝ (flrwBox : Set (ℝ × ℝ)) := (convex_Ioo _ _).prod (convex_Ioo _ _)

theorem convex_upperHalf : Convex ℝ (upperHalf : Set (ℝ × ℝ)) :=
  (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)

/-- **Causally arc-connected on every open set.** -/
theorem chronalPlane_causallyArcConnectedOn (W : Opens (ℝ × ℝ)) :
    chronalPlane.CausallyArcConnectedOn W := by
  rw [causallyArcConnectedOn_iff]
  intro U _ p q
  have hlt : chronalPlane.lt U p q →
      ∃ c : ℝ → ℝ × ℝ, chronalPlane.ChronalCurveOn U c 0 1 ∧ c 0 = p ∧ c 1 = q := fun h =>
    nullJumpPlane_lt_iff_exists_chronalCurveOn.1 h
  refine ⟨?_, hlt⟩
  rintro (h | ⟨rfl, hp⟩)
  · obtain ⟨c, hc, h0, h1⟩ := hlt h
    exact ⟨c, hc.causalCurveOn, h0, h1⟩
  · exact ⟨fun _ => p, causalCurveOn_const hp, rfl, rfl⟩

/-- **Future one-connected on every convex open set**, by convex combinations. -/
theorem chronalPlane_futureOneConnectedOn {W : Opens (ℝ × ℝ)}
    (hW : Convex ℝ (W : Set (ℝ × ℝ))) : chronalPlane.FutureOneConnectedOn W := by
  intro p q γ₀ γ₁ h₀ hp₀ hq₀ h₁ hp₁ hq₁
  have c₀ := CurveOn.continuousOn chronalPlane.isRelFamily_lt h₀
  have c₁ := CurveOn.continuousOn chronalPlane.isRelFamily_lt h₁
  refine ⟨fun t s => (1 - t) • γ₀ s + t • γ₁ s, ?_, fun t ht => ?_, fun t _ => ?_, fun t _ => ?_,
    fun s _ => ?_, fun s _ => ?_⟩
  · have hc : ContinuousOn (fun x : ℝ × ℝ => (1 - x.1) • γ₀ x.2 + x.1 • γ₁ x.2)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_fst).smul
        (c₀.comp continuousOn_snd fun x hx => hx.2)).add
        (continuousOn_fst.smul (c₁.comp continuousOn_snd fun x hx => hx.2))
    exact hc
  · refine rationalJumpPlane_chronalCurveOn_of_continuousOn ((continuousOn_const.smul c₀).add
      (continuousOn_const.smul c₁)) (fun s hs => hW (h₀.mem s hs) (h₁.mem s hs)
        (by linarith [ht.2]) ht.1 (by ring)) fun s hs s' hs' h => ?_
    obtain ⟨a1, a2⟩ := rationalJumpPlane_lt_imp (h₀.lt_of_lt hs.1 h hs'.2)
    obtain ⟨b1, b2⟩ := rationalJumpPlane_lt_imp (h₁.lt_of_lt hs.1 h hs'.2)
    have key : ∀ A B : ℝ, 0 < A → 0 < B → 0 < (1 - t) * A + t * B := fun A B hA hB => by
      rcases ht.2.lt_or_eq with ht1 | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht1) hA) (mul_nonneg ht.1 hB.le)
      · simpa using hB
    have k1 := key _ _ (sub_pos.2 a1) (sub_pos.2 b1)
    have k2 := key _ _ (sub_pos.2 a2) (sub_pos.2 b2)
    simp only [RationalJumpChronal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    constructor <;> linarith
  · show (1 - t) • γ₀ 0 + t • γ₁ 0 = γ₀ 0
    rw [hp₁, ← hp₀, ← add_smul, sub_add_cancel, one_smul]
  · show (1 - t) • γ₀ 1 + t • γ₁ 1 = γ₀ 1
    rw [hq₁, ← hq₀, ← add_smul, sub_add_cancel, one_smul]
  · show (1 - 0) • γ₀ s + (0 : ℝ) • γ₁ s = γ₀ s
    simp
  · show (1 - 1) • γ₀ s + (1 : ℝ) • γ₁ s = γ₁ s
    simp

variable {G : Opens (ℝ × ℝ)}

/-- The chronology of the plane read in `G`. -/
theorem chronalPlane_relativeTo_lt {U : Opens (ℝ × ℝ)} {x y : ℝ × ℝ} :
    (chronalPlane.relativeTo G).lt U x y ↔ TransGen (rationalJumpChronalStep (U ⊓ G)) x y := Iff.rfl

/-- In the opens of `G`, the plane read in `G` has the chronology of the plane. -/
theorem chronalPlane_agreesOn_relativeTo {V : Opens (ℝ × ℝ)} (hV : V ≤ G) :
    chronalPlane.ChronologyAgreesOn (chronalPlane.relativeTo G) V := fun U hU x y => by
  rw [chronalPlane_relativeTo_lt, inf_eq_left.2 (hU.trans hV)]
  exact Iff.rfl

/-- A timelike path of `Ũ ∩ G` is a chronal curve of `Ũ` for the plane read in `G`. -/
theorem chronalPlane_relativeTo_chronalCurveOn {c : ℝ → ℝ × ℝ} (hcont : Continuous c)
    (hmaps : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ flrwBox ⊓ G)
    (hm : ∀ s s', s < s' → RationalJumpChronal (c s) (c s')) :
    (chronalPlane.relativeTo G).ChronalCurveOn flrwBox c 0 1 := by
  have h : chronalPlane.ChronalCurveOn (flrwBox ⊓ G) c 0 1 :=
    rationalJumpPlane_chronalCurveOn_of_continuousOn hcont.continuousOn hmaps
      fun s _ s' _ h => hm s s' h
  exact CurveOn.mono_opens (chronalPlane.relativeTo G).isRelFamily_lt
    ((chronalPlane_agreesOn_relativeTo inf_le_right).chronalCurveOn h) inf_le_left

/-- The diamond of `flrwBox` from `(0, 0)` to `(7/2, 0)`, for the plane read in `G`, is bounded. -/
theorem planeDiamond_closure_subset :
    closure ((chronalPlane.relativeTo G).Iplus flrwBox {((0 : ℝ), (0 : ℝ))} ∩
      (chronalPlane.relativeTo G).Iminus flrwBox {((5 * (7 / 10) : ℝ), (0 : ℝ))}) ⊆
      Icc (0 : ℝ) (7 / 2) ×ˢ Icc (-(7 / 2) : ℝ) (7 / 2) := by
  refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
  rintro z ⟨h1, h2⟩
  obtain ⟨a1, a2⟩ := rationalJumpPlane_lt_imp (Precausality.mem_Iplus_singleton.1 h1)
  obtain ⟨b1, b2⟩ := rationalJumpPlane_lt_imp (Precausality.mem_Iminus_singleton.1 h2)
  simp only at a1 a2 b1 b2
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **A past boundary chart at `(0, 0)`** for the plane read in an open `G` whose complement lies in
the walls `{|x| = 1, t ≤ 4}`, of any open `W` that contains `{t > 0}` and misses `{t = 0}`. The domain
is `(−3, 11) × (−5, 5)`, the inside `{t > 0} ∩ G`, the vertical curve `s ↦ (5 s, 0)`, `s₀ = 7/10`. -/
noncomputable def planeChartData (hG : ∀ z, z ∉ G → |z.2| = 1 ∧ z.1 ≤ 4) {W : Opens (ℝ × ℝ)}
    (hW : upperHalf ≤ W) (hW0 : ∀ x : ℝ, ((0 : ℝ), x) ∉ W) :
    (chronalPlane.relativeTo G).PastBoundaryChartData W flrwBox (0, 0) where
  mem := by
    show ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-3 : ℝ) 11 ×ˢ Ioo (-5 : ℝ) 5
    norm_num
  not_mem := hW0 0
  inside := flrwBox ⊓ upperHalf ⊓ G
  inside_le := fun _ hz => ⟨hW hz.1.2, hz.1.1⟩
  futureClosed := by
    intro x hx z hz
    have hx0 : 0 < x.1 := hx.1.2
    refine Precausality.mem_Iplus_singleton.2 (chronalPlane_relativeTo_lt.2 ?_)
    have h : TransGen (rationalJumpChronalStep (flrwBox ⊓ G)) x z :=
      Precausality.mem_Iplus_singleton.1 hz
    clear hz
    have hstep : ∀ a b, 0 < a.1 → rationalJumpChronalStep (flrwBox ⊓ G) a b →
        rationalJumpChronalStep (flrwBox ⊓ upperHalf ⊓ G ⊓ G) a b := by
      intro a b ha hab
      have hb : 0 < b.1 := by linarith [hab.1.1, hab.1.2]
      exact ⟨hab.1, fun w hw => ⟨⟨⟨(hab.2 hw).1, convex_upperHalf.segment_subset ha hb hw⟩,
        (hab.2 hw).2⟩, (hab.2 hw).2⟩⟩
    induction h with
    | single h => exact TransGen.single (hstep _ _ hx0 h)
    | tail h1 h2 ih =>
      have := rationalJumpPlane_lt_imp h1
      exact ih.tail (hstep _ _ (by linarith [this.1, this.2]) h2)
  curve s := (5 * s, 0)
  chronalCurveOn := by
    refine chronalPlane_relativeTo_chronalCurveOn (by fun_prop) (fun t ht => ⟨?_, ?_⟩)
      fun s s' h => ⟨by simp only; linarith, by simp only; linarith⟩
    · exact ⟨⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩, by norm_num, by norm_num⟩
    · by_contra h
      simpa using (hG _ h).1
  curve_zero := by simp
  curve_mem := by
    intro t ht
    refine ⟨⟨⟨⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩, by norm_num,
      by norm_num⟩, ?_⟩, ?_⟩
    · show 0 < 5 * t
      linarith [ht.1]
    · by_contra h
      simpa using (hG _ h).1
  s₀ := 7 / 10
  s₀_mem := by norm_num
  isCompact_closure :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (planeDiamond_closure_subset (G := G))
  closure_subset := (planeDiamond_closure_subset (G := G)).trans fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  avoid := by
    intro K hK hKb
    -- a bound `m < 5` of `x` on `K`, at least `2`
    obtain ⟨m, hm⟩ : ∃ m, IsGreatest (insert 2 (Prod.snd '' K)) m :=
      ((hK.image continuous_snd).insert 2).exists_isGreatest ⟨2, mem_insert _ _⟩
    have hm2 : 2 ≤ m := hm.2 (mem_insert _ _)
    have hm5 : m < 5 := by
      rcases hm.1 with h | ⟨z, hz, h⟩
      · rw [h]; norm_num
      · rw [← h]; exact (hKb hz).2.2
    have hGσ : ∀ t : ℝ, ((t, (m + 5) / 2) : ℝ × ℝ) ∈ G := by
      intro t
      by_contra h
      have := (hG _ h).1
      simp only at this
      rw [abs_of_pos (by linarith)] at this
      linarith
    have hbox : ∀ t ∈ Icc (0 : ℝ) 1, (((21 / 2) * t, (m + 5) / 2) : ℝ × ℝ) ∈ flrwBox :=
      fun t ht => ⟨⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩,
        by simp only; linarith, by simp only; linarith⟩
    refine ⟨fun t => ((21 / 2) * t, (m + 5) / 2), chronalPlane_relativeTo_chronalCurveOn
      (by fun_prop) (fun t ht => ⟨hbox t ht, hGσ _⟩) fun s s' h => ⟨by simp only; linarith,
        by simp only; linarith⟩, ?_, fun t ht => ⟨⟨⟨hbox t ⟨ht.1.le, ht.2⟩, ?_⟩, hGσ _⟩, ?_⟩, ?_⟩
    · simpa using hW0 ((m + 5) / 2)
    · show 0 < (21 / 2) * t
      linarith [ht.1]
    · intro h
      have := hm.2 (mem_insert_of_mem _ (mem_image_of_mem Prod.snd h))
      simp only at this
      linarith
    · refine chronalPlane_relativeTo_lt.2 (TransGen.single ⟨⟨by simp only; linarith,
        by simp only; linarith⟩, fun w hw => ⟨?_, ?_⟩⟩)
      · exact convex_flrwBox.segment_subset (show ((5 * 1, 0) : ℝ × ℝ) ∈ Ioo (-3 : ℝ) 11 ×ˢ
          Ioo (-5 : ℝ) 5 by norm_num) (hbox 1 ⟨zero_le_one, le_rfl⟩) hw
      · by_contra h
        obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
        have := (hG _ h).2
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
        nlinarith

/-! ### Two causalities that come from no single one -/

/-- The lower open set `{t < −1}`. -/
def lowerPart : Opens (ℝ × ℝ) := ⟨{z | z.1 < -1}, isOpen_lt continuous_fst continuous_const⟩

theorem upperHalf_disjoint_lowerPart : ∀ z, z ∈ upperHalf → z ∉ lowerPart := fun z h h' => by
  have h1 : 0 < z.1 := h
  have h2 : z.1 < -1 := h'
  linarith

/-- The chronology of the plane on `{t > 0}` and its time reversal on `{t < −1}`. -/
def flippedPlane : Causality (ℝ × ℝ) :=
  onDisjoint chronalPlane chronalPlane.dual upperHalf_disjoint_lowerPart

/-- **An instance with two causalities that are the restrictions of no single one.**
`W = {t > 0} ∪ {t < −1}`, with `flippedPlane`, and the chart `(−3, 11) × (−5, 5)` with the chronology
of the plane. There is a past boundary chart of `W` at `(0, 0)` whose inside satisfies both
hypotheses of `not_pastBoundaryChartData_of_agreesOn`, and is relatively closed in `W ∩ Ũ`. In
`{t < −1}`, which the chart meets, the two chronologies are opposite, so no causality of the plane
has the first in `W` and the second in `Ũ`. The hypotheses on `W` (arc-connectedness, (A), (B)) are
not part of the statement. -/
theorem flippedPlane_instance :
    ∃ d : (chronalPlane.relativeTo ⊤).PastBoundaryChartData (upperHalf ⊔ lowerPart) flrwBox (0, 0),
      flippedPlane.ChronologyAgreesOn (chronalPlane.relativeTo ⊤) d.inside ∧
      closure (d.inside : Set (ℝ × ℝ)) ∩ (upperHalf ⊔ lowerPart : Opens (ℝ × ℝ)) ∩ flrwBox ⊆
        d.inside ∧
      (∀ x ∈ d.inside, flippedPlane.Iplus ((upperHalf ⊔ lowerPart) ⊓ flrwBox) {x} ⊆ d.inside) ∧
      ¬ ∃ D : Causality (ℝ × ℝ), D.ChronologyAgreesOn flippedPlane (upperHalf ⊔ lowerPart) ∧
        D.ChronologyAgreesOn (chronalPlane.relativeTo ⊤) flrwBox := by
  refine ⟨planeChartData (G := ⊤) (fun z hz => absurd trivial hz) le_sup_left ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (h | h)
    · exact lt_irrefl (0 : ℝ) h
    · have : (0 : ℝ) < -1 := h
      linarith
  · intro U hU x y
    have hUA : U ≤ upperHalf := fun z hz => (hU hz).1.2
    rw [← chronalPlane_agreesOn_relativeTo (V := U) le_top U le_rfl x y]
    constructor
    · rintro (h | h)
      · exact chronalPlane.lt_mono inf_le_left h
      · have h' := chronalPlane.dual.lt_mem_left h
        exact absurd h'.2 (upperHalf_disjoint_lowerPart _ (hUA h'.1))
    · intro h
      refine Or.inl ?_
      rwa [inf_eq_left.2 hUA]
  · rintro z ⟨⟨hcl, hzW⟩, hzb⟩
    have h0 : (0 : ℝ) ≤ z.1 := by
      have hsub : closure (((flrwBox ⊓ upperHalf ⊓ ⊤ : Opens (ℝ × ℝ))) : Set (ℝ × ℝ)) ⊆
          {z | 0 ≤ z.1} :=
        closure_minimal (fun w hw => le_of_lt (show 0 < w.1 from hw.1.2))
          (isClosed_le continuous_const continuous_fst)
      exact hsub hcl
    refine ⟨⟨hzb, ?_⟩, trivial⟩
    rcases hzW with h | h
    · exact h
    · have : z.1 < -1 := h
      linarith
  · rintro x hx z hz
    rcases (Precausality.mem_Iplus_singleton.1 hz :
      flippedPlane.lt ((upperHalf ⊔ lowerPart) ⊓ flrwBox) x z) with h | h
    · have := chronalPlane.lt_mem_right h
      exact ⟨⟨this.1.2, this.2⟩, trivial⟩
    · exact absurd (chronalPlane.dual.lt_mem_left h).2 (upperHalf_disjoint_lowerPart _ hx.1.2)
  · rintro ⟨D, h1, h2⟩
    let U : Opens (ℝ × ℝ) := flrwBox ⊓ lowerPart
    have hseg : chronalPlane.lt U (-(5 / 2), 0) (-2, 0) := by
      refine TransGen.single ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      have hconv : Convex ℝ (U : Set (ℝ × ℝ)) :=
        convex_flrwBox.inter ((convex_Iio (-1 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ))
      refine hconv.segment_subset ⟨?_, ?_⟩ ⟨?_, ?_⟩
      · show ((-(5 / 2), 0) : ℝ × ℝ) ∈ Ioo (-3 : ℝ) 11 ×ˢ Ioo (-5 : ℝ) 5
        norm_num
      · show (-(5 / 2) : ℝ) < -1
        norm_num
      · show ((-2, 0) : ℝ × ℝ) ∈ Ioo (-3 : ℝ) 11 ×ˢ Ioo (-5 : ℝ) 5
        norm_num
      · show (-2 : ℝ) < -1
        norm_num
    have hD1 : D.lt U (-(5 / 2), 0) (-2, 0) := (h2 U inf_le_left _ _).2
      ((chronalPlane_agreesOn_relativeTo (V := U) le_top U le_rfl _ _).1 hseg)
    have hD2 : D.lt U (-2, 0) (-(5 / 2), 0) := by
      refine (h1 U (inf_le_right.trans le_sup_right) _ _).2 (Or.inr ?_)
      show chronalPlane.lt (U ⊓ lowerPart) (-(5 / 2), 0) (-2, 0)
      rwa [inf_eq_left.2 (inf_le_right : U ≤ lowerPart)]
    have h3 : (chronalPlane.relativeTo ⊤).lt U (-2, 0) (-(5 / 2), 0) := (h2 U inf_le_left _ _).1 hD2
    have := (rationalJumpPlane_lt_imp h3).1
    norm_num at this

/-! ### The agreement on the inside alone does not give the confinement -/

/-- The complement of the walls `{|x| = 1, t ≤ 4}`. -/
def offWalls : Opens (ℝ × ℝ) :=
  ⟨{z | |z.2| = 1 ∧ z.1 ≤ 4}ᶜ, ((isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_le continuous_fst continuous_const)).isOpen_compl⟩

theorem not_mem_offWalls {z : ℝ × ℝ} (hz : z ∉ offWalls) : |z.2| = 1 ∧ z.1 ≤ 4 := not_not.1 hz

/-- Below the top of the walls, the past of a point between them stays between them. -/
theorem abs_snd_lt_one_of_lt_offWalls {U : Opens (ℝ × ℝ)} {z y : ℝ × ℝ}
    (h : (chronalPlane.relativeTo offWalls).lt U z y) (hy : y.1 ≤ 4) (hy1 : |y.2| < 1) :
    |z.2| < 1 := by
  have h' : TransGen (rationalJumpChronalStep (U ⊓ offWalls)) z y := h
  clear h
  have hstep : ∀ a b, rationalJumpChronalStep (U ⊓ offWalls) a b → b.1 ≤ 4 → |b.2| < 1 →
      |a.2| < 1 := by
    intro a b hab hb hb1
    by_contra hcon
    -- the segment crosses `|x| = 1`, before the time of `b`
    have hcont : ContinuousOn (fun θ : ℝ => |(a + θ • (b - a)).2|) (Icc 0 1) := by fun_prop
    obtain ⟨θ, hθ, hθ1⟩ := intermediate_value_Icc' zero_le_one hcont
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by simpa using hb1.le, by simpa using not_lt.1 hcon⟩)
    have hmem : a + θ • (b - a) ∈ offWalls := (hab.2 (by
      rw [segment_eq_image']; exact ⟨θ, hθ, rfl⟩)).2
    refine hmem ⟨hθ1, ?_⟩
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    nlinarith [hab.1.1, hab.1.2, hθ.1, hθ.2]
  induction h' using TransGen.head_induction_on with
  | single h => exact hstep _ _ h hy hy1
  | head h1 h2 ih =>
    have := rationalJumpPlane_lt_imp h2
    exact hstep _ _ h1 (by linarith [this.1, this.2]) ih

/-- **Step (b) fails under the agreement on the inside alone.** `W = {t > 0}` with the plane's
chronology is causally arc-connected and future one-connected, with `≤_W` antisymmetric, and the
plane read off two walls has a past boundary chart of `W` at `(0, 0)` with the same chronology in the
inside; yet for some `0 < s < s₀` the diamond of `W` from `γ̃ s` to `γ̃ s₀` is not in the chart
diamond: the curves of `W` cross the walls, which lie in `W ∩ Ũ` and on the frontier of the inside.
So the inside is not future closed for `C` here, and the second hypothesis of
`PastBoundaryChartData.Iplus_inter_Iminus_subset_of_agreesOn` cannot be dropped. (A) and (B) are not
claimed for this `W`: that the conclusion of the theorem fails is not proved. -/
theorem offWalls_confinement_fails :
    chronalPlane.CausallyArcConnectedOn upperHalf ∧ chronalPlane.FutureOneConnectedOn upperHalf ∧
      (∀ ⦃x y : ℝ × ℝ⦄, chronalPlane.le upperHalf x y → chronalPlane.le upperHalf y x → x = y) ∧
      ∃ d : (chronalPlane.relativeTo offWalls).PastBoundaryChartData upperHalf flrwBox (0, 0),
        chronalPlane.ChronologyAgreesOn (chronalPlane.relativeTo offWalls) d.inside ∧
        ∃ s ∈ Ioo 0 d.s₀, ¬ (chronalPlane.Iplus upperHalf {d.curve s} ∩
          chronalPlane.Iminus upperHalf {d.curve d.s₀} ⊆
            (chronalPlane.relativeTo offWalls).Iplus flrwBox {(0, 0)} ∩
              (chronalPlane.relativeTo offWalls).Iminus flrwBox {d.curve d.s₀}) := by
  refine ⟨chronalPlane_causallyArcConnectedOn _, chronalPlane_futureOneConnectedOn convex_upperHalf,
    ?_, planeChartData (fun _ => not_mem_offWalls) le_rfl (fun x h => lt_irrefl (0 : ℝ) h),
    chronalPlane_agreesOn_relativeTo inf_le_right, 1 / 100, ⟨by norm_num, ?_⟩, fun hsub => ?_⟩
  · rintro x y (h1 | ⟨h, -⟩) h2
    · rcases h2 with h2 | ⟨h, -⟩
      · have a := rationalJumpPlane_lt_imp h1
        have b := rationalJumpPlane_lt_imp h2
        linarith [a.1, a.2, b.1, b.2]
      · exact h.symm
    · exact h
  · show (1 / 100 : ℝ) < 7 / 10
    norm_num
  · have hz : ((7 / 4, 3 / 2) : ℝ × ℝ) ∈ chronalPlane.Iplus upperHalf {(5 * (1 / 100), 0)} ∩
        chronalPlane.Iminus upperHalf {(5 * (7 / 10), 0)} := by
      refine ⟨Precausality.mem_Iplus_singleton.2 (TransGen.single ⟨⟨by norm_num, by norm_num⟩,
          convex_upperHalf.segment_subset ?_ ?_⟩),
        Precausality.mem_Iminus_singleton.2 (TransGen.single ⟨⟨by norm_num, by norm_num⟩,
          convex_upperHalf.segment_subset ?_ ?_⟩)⟩
      · show (0 : ℝ) < 5 * (1 / 100)
        norm_num
      · show (0 : ℝ) < 7 / 4
        norm_num
      · show (0 : ℝ) < 7 / 4
        norm_num
      · show (0 : ℝ) < 5 * (7 / 10)
        norm_num
    have h := abs_snd_lt_one_of_lt_offWalls
      (Precausality.mem_Iminus_singleton.1 (hsub hz).2)
      (show (5 * (7 / 10) : ℝ) ≤ 4 by norm_num) (show |(0 : ℝ)| < 1 by norm_num)
    norm_num [abs_of_pos] at h

end Plane

end Causal
