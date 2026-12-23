import Causal.CorrespondingPoints
import Causal.StrongCausality

/-!
# The past at a singular set: the localisation properties CBG consumes, and their `K`-calculus

Target `T-abs-hoist-cbg-geometry` (DEC-197, DEC-311). **ETT layer**: any causality `C` on a
topological space, `S` a set of points standing for `sing₀(M)`; no metric, no model. No label is
marked. Cited, unmarked: `def:strongly_tarentin_point`, `rem:btz_pas_tarentin` —
`ETT.tex:1358`, `defi:causal_E0` — `ETT.tex:1344`, `prop:K_calcul` — `ETT.tex:1557`,
`prop:K_monotone`, `prop:K_densite_sing` — `ETT.tex:1634`.

DEC-311: the consequences of `Causality.SingularFlatAxioms` that the CBG proofs consume are the
localisation properties of `Causal.CBG.Geometry`; the bundle is the models' source for them
(layer 3, `Causal.CBG.FromModel`). Those with no ladder node are named here.

> for a singular point $p\in \sing(\mass{0})$, $I^-(p)=\emptyset$ and
> $J^-(p)=\{\r=0,~\tau\leq \tau(p)\}$ (`ETT.tex:1346–1347`)

> Every point of a $\mass{\geq 0}$-manifold is strongly tarentin in the future, and the points which
> fail to be strongly tarentin in the past are exactly the BTZ points (`ETT.tex:1359–1360`)

> if $M$ is causal and $p\in \sing_0(M)$, then $K^-(p)=J^-(p)\setminus \{p\}$ (`ETT.tex:1561`)

## What is defined

* `StronglyTarentinFuture C`: `Z⁺(M) = M`.
* `StronglyTarentinPastOff C S`: every point off `S` is in `Z⁻(M)`.
* `ChronalPastEmptyOn C S`: `I⁻(p) = ∅` at the points of `S`.
* `KPastOn C S`: `K⁻(p) = J⁻(p) ∖ {p}` at the points of `S`.
* `KPastDenseOn C S`: a point of `S` is in the closure of `K⁻(x)` for every `x` above it.

All five hold with `S = ∅` as soon as `Z⁺ = Z⁻ = M` (the last three are then vacuous): the smooth
case.

## What is proved (no `sorry`)

* The `K`-calculus of the CBG proofs from these properties and push-up:
  `KPastDenseOn.Jminus_subset_closure_Kminus` (`J⁻(x) ⊆ closure K⁻(x)` at every `x`),
  `StronglyTarentinFuture.Jplus_subset_closure_Kplus`, `KPastDenseOn.Kminus_subset_of_le`
  (`q ≤ p ⇒ K⁻(q) ⊆ K⁻(p)`, `C` causal), `StronglyTarentinFuture.Kplus_subset_of_le`. So neither
  the density of `K⁺`, nor the monotony of `K^±`, nor `Iplus_of_lt` is a property CBG has to ask.
* `J^±(p) ≠ {p}` on a connected T1 space with two points (`Jplus_ne_singleton`,
  `Jminus_ne_singleton`).
* **Two redundancies among the properties.** `tarentin_of_KPastDenseOn`: `C.Tarentin` follows from
  the two strong-tarentin properties and `KPastDenseOn`. `KPastDenseOn.of_tarentin`:
  conversely `KPastDenseOn` follows from `C.Tarentin` and the other properties, causality, push-up
  and causal arc-connectedness. A model may discharge either one and get the other.

## Hypothesis checklist

| paper | here |
|---|---|
| `E_{≥0}`-manifold | ⚠ weakened: a causality with the properties above, each named |
| `sing₀(M)` | ⚠ weakened: any set `S` |
| second countable | ⚠ weakened: first countable (for `K^±` along sequences) |
| `prop:K_monotone`: causal | ✓ carried on the `K⁻` side, not used on the `K⁺` side |

## SCOPE (disclosed)

* The properties are not time-symmetric: at a BTZ point `I⁻(p) = ∅` and `p ∈ Z⁺`. There is no past
  form of the `S`-relative ones.
* That the properties hold with `S ≠ ∅` is a model fact: `Causal.Causality.SingularFlatAxioms` gives
  them (`Causal.CBG.FromModel`), and `E₀` satisfies it (`Causal.E0.singularFlatAxioms`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M]

/-! ### The properties -/

section Defs

variable (C : Causality M) (S : Set M)

/-- **Every point is strongly tarentin in the future**, `Z⁺(M) = M` (`rem:btz_pas_tarentin`,
`ETT.tex:1358`): `I⁺(p)` accumulates at `p`. -/
def StronglyTarentinFuture : Prop := ∀ p, p ∈ C.Zplus

/-- **The points off `S` are strongly tarentin in the past**, `M ∖ S ⊆ Z⁻(M)`
(`rem:btz_pas_tarentin`, `S = sing₀(M)`). -/
def StronglyTarentinPastOff : Prop := ∀ p ∉ S, p ∈ C.Zminus

/-- **The chronological past is empty on `S`** (`defi:causal_E0`, `ETT.tex:1349`). -/
def ChronalPastEmptyOn : Prop := ∀ p ∈ S, C.Iminus ⊤ {p} = ∅

/-- **`K⁻(p) = J⁻(p) ∖ {p}` on `S`** (`prop:K_calcul` (c)). -/
def KPastOn : Prop := ∀ p ∈ S, C.Kminus ⊤ {p} = C.Jminus ⊤ {p} \ {p}

/-- **`K⁻` is dense at the points of `S`** (`prop:K_densite_sing` at a singular point of the past):
`p ∈ S` is a limit of points of `K⁻(x)`, for every `x ≥ p`. -/
def KPastDenseOn : Prop := ∀ p ∈ S, ∀ x, C.le ⊤ p x → p ∈ closure (C.Kminus ⊤ {x})

end Defs

variable {C : Causality M} {S : Set M} {p q x : M}

/-! ### The `K`-calculus -/

/-- **`J⁻(x) ⊆ closure K⁻(x)` at every point** (`prop:K_densite_sing`, past half): at the points of
`S` below `x` it is the property, off `S` it is `Z⁻` and push-up. -/
theorem KPastDenseOn.Jminus_subset_closure_Kminus [FirstCountableTopology M]
    (hD : C.KPastDenseOn S) (hP : C.PushUp) (hZ : C.StronglyTarentinPastOff S)
    (hK : C.KPastOn S) (x : M) : C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x}) := by
  intro y hy
  have hyx : C.le ⊤ y x := by simpa using hy
  by_cases hyS : y ∈ S
  · exact hD y hyS x hyx
  by_cases hxS : x ∈ S
  · refine subset_closure ?_
    rw [hK x hxS]
    exact ⟨hy, fun h => hyS (by rw [mem_singleton_iff] at h; exact h ▸ hxS)⟩
  · rw [hP.Kminus_eq_Iminus (hZ x hxS), mem_closure_iff_nhds]
    intro N hN
    obtain ⟨w, hw, hwN⟩ := hZ y hyS N hN
    have hwy : C.lt ⊤ w y := by simpa using hw
    exact ⟨w, hwN, by simpa using hP.lt_of_lt_of_le hwy hyx⟩

/-- **`J⁺(x) ⊆ closure K⁺(x)`** (`prop:K_densite_sing`, future half), from `Z⁺ = M` and push-up. -/
theorem StronglyTarentinFuture.Jplus_subset_closure_Kplus [FirstCountableTopology M]
    (hZ : C.StronglyTarentinFuture) (hP : C.PushUp) (x : M) :
    C.Jplus ⊤ {x} ⊆ closure (C.Kplus ⊤ {x}) := by
  rw [hP.Kplus_eq_Iplus (hZ x)]
  intro y hy
  have hxy : C.le ⊤ x y := by simpa using hy
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨w, hw, hwN⟩ := hZ y N hN
  have hyw : C.lt ⊤ y w := by simpa using hw
  exact ⟨w, hwN, by simpa using hP.lt_of_le_of_lt hxy hyw⟩

/-- **`K⁻` is monotone** (`prop:K_monotone`, past half). For `p ∉ S`, a point `x ∈ K⁻(q)` has `J⁺(x)`
a neighbourhood of `q ∈ closure I⁻(p)`, so `x ≤ w ≪ p`; no chronological relation at the singular
points is asked. -/
theorem KPastDenseOn.Kminus_subset_of_le [FirstCountableTopology M] (hD : C.KPastDenseOn S)
    (hc : C.IsCausal) (hP : C.PushUp) (hZ : C.StronglyTarentinPastOff S)
    (hI : C.ChronalPastEmptyOn S) (hK : C.KPastOn S) (hqp : C.le ⊤ q p) :
    C.Kminus ⊤ {q} ⊆ C.Kminus ⊤ {p} := by
  intro x hx
  by_cases hpS : p ∈ S
  · have hqS : q ∈ S := by
      by_contra hqS
      obtain ⟨w, hw⟩ := Iminus_nonempty_of_mem_Zminus (hZ q hqS)
      have hwq : C.lt ⊤ w q := by simpa using hw
      have hwp : w ∈ C.Iminus ⊤ {p} := by simpa using hP.lt_of_lt_of_le hwq hqp
      rw [hI p hpS] at hwp
      exact hwp
    rw [hK q hqS] at hx
    rw [hK p hpS]
    obtain ⟨hxq, hxne⟩ := hx
    have hxq' : C.le ⊤ x q := by simpa using hxq
    refine ⟨by simpa using C.le_trans hxq' hqp, fun hxp => hxne ?_⟩
    rw [mem_singleton_iff] at hxp ⊢
    subst hxp
    exact hc hxq' hqp
  · have hcl : q ∈ closure (C.Kminus ⊤ {p}) :=
      hD.Jminus_subset_closure_Kminus hP hZ hK p (by simpa using hqp)
    rw [hP.Kminus_eq_Iminus (hZ p hpS)] at hcl ⊢
    obtain ⟨w, hwx, hwp⟩ := mem_closure_iff_nhds.1 hcl _ (Jplus_mem_nhds_of_mem_Kminus hx)
    have hxw : C.le ⊤ x w := by simpa using hwx
    have hwp' : C.lt ⊤ w p := by simpa using hwp
    simpa using hP.lt_of_le_of_lt hxw hwp'

/-- **`K⁺` is antitone** (`prop:K_monotone`, future half), from `Z⁺ = M` and push-up. -/
theorem StronglyTarentinFuture.Kplus_subset_of_le [FirstCountableTopology M]
    (hZ : C.StronglyTarentinFuture) (hP : C.PushUp) (hqp : C.le ⊤ q p) :
    C.Kplus ⊤ {p} ⊆ C.Kplus ⊤ {q} := by
  rw [hP.Kplus_eq_Iplus (hZ p), hP.Kplus_eq_Iplus (hZ q)]
  intro x hx
  have hpx : C.lt ⊤ p x := by simpa using hx
  simpa using hP.lt_of_le_of_lt hqp hpx

/-! ### `J^±(p) ≠ {p}` -/

section NeSingleton

variable [T1Space M] [ConnectedSpace M] [Nontrivial M]

/-- In a connected T1 space with two points, a non-empty open set is not inside `{p}`. -/
theorem not_subset_singleton_of_isOpen {O : Set M} (hO : IsOpen O) (hne : O.Nonempty) :
    ¬ O ⊆ {p} := by
  intro hsub
  have hOp : O = {p} := (subset_singleton_iff_eq.1 hsub).resolve_left hne.ne_empty
  rw [hOp] at hO
  have := (isClopen_iff.1 ⟨isClosed_singleton, hO⟩).resolve_left (singleton_ne_empty p)
  obtain ⟨y, hy⟩ := exists_ne p
  exact hy (by simpa using (this ▸ mem_univ y : y ∈ ({p} : Set M)))

/-- `J⁺(p) ≠ {p}` when `Z⁺ = M`. -/
theorem StronglyTarentinFuture.Jplus_ne_singleton (hZ : C.StronglyTarentinFuture) (p : M) :
    C.Jplus ⊤ {p} ≠ {p} := fun hJ =>
  not_subset_singleton_of_isOpen isOpen_Iplus (Iplus_nonempty_of_mem_Zplus (hZ p))
    (hJ ▸ Iplus_subset_Jplus)

/-- `J⁻(p) ≠ {p}` at every point: off `S` by `Z⁻`, on `S` because `J⁻(p) ∖ {p} = K⁻(p)`
accumulates at `p`. -/
theorem KPastDenseOn.Jminus_ne_singleton (hD : C.KPastDenseOn S)
    (hZ : C.StronglyTarentinPastOff S) (hK : C.KPastOn S) (p : M) : C.Jminus ⊤ {p} ≠ {p} := by
  intro hJ
  by_cases hp : p ∈ S
  · have := hD p hp p (C.le_refl trivial)
    rw [hK p hp, hJ, sdiff_self] at this
    simp at this
  · exact not_subset_singleton_of_isOpen isOpen_Iminus (Iminus_nonempty_of_mem_Zminus (hZ p hp))
      (hJ ▸ Iminus_subset_Jminus)

end NeSingleton

/-! ### Two redundancies among the properties -/

/-- **Tarentin from the density of `K⁻`**: `C.Tarentin` follows from `Z⁺ = M`, `Z⁻ ⊇ M ∖ S` and
`KPastDenseOn`. At `x ∈ S`, a point `a ∈ K⁻(x)` near `x` has `J⁺(a)` a neighbourhood
of `x`. -/
theorem tarentin_of_KPastDenseOn [FirstCountableTopology M] (hZp : C.StronglyTarentinFuture)
    (hZ : C.StronglyTarentinPastOff S) (hD : C.KPastDenseOn S) : C.Tarentin := by
  intro x U hU
  obtain ⟨b, hb, hbU⟩ := hZp x U hU
  have hxb : C.lt ⊤ x b := by simpa using hb
  obtain ⟨a, haU, ha⟩ : ∃ a ∈ U, C.Jplus ⊤ {a} ∈ 𝓝 x := by
    by_cases hx : x ∈ S
    · obtain ⟨a, haU, ha⟩ := mem_closure_iff_nhds.1 (hD x hx x (C.le_refl trivial)) U hU
      exact ⟨a, haU, Jplus_mem_nhds_of_mem_Kminus ha⟩
    · obtain ⟨a, ha, haU⟩ := hZ x hx U hU
      exact ⟨a, haU, Jplus_mem_nhds_of_lt (by simpa using ha)⟩
  refine ⟨a, haU, b, hbU, mem_interior_iff_mem_nhds.2 (inter_mem ?_ ha)⟩
  exact mem_of_superset (isOpen_Iminus.mem_nhds (by simpa using hxb)) Iminus_subset_Jminus

/-- `S` is closed when it is the set of the points with empty chronological past. -/
theorem ChronalPastEmptyOn.isClosed (hI : C.ChronalPastEmptyOn S)
    (hZ : C.StronglyTarentinPastOff S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨w, hw⟩ := Iminus_nonempty_of_mem_Zminus (hZ x hx)
  have hwx : x ∈ C.Iplus ⊤ {w} := by simpa using hw
  refine mem_of_superset (isOpen_Iplus.mem_nhds hwx) fun y hy hyS => ?_
  have hwy : w ∈ C.Iminus ⊤ {y} := by simpa using hy
  rw [hI y hyS] at hwy
  exact hwy

/-- **Density of `K⁻` from tarentin**: `KPastDenseOn` follows from `C.Tarentin`, the other
properties, causality, push-up and causal arc-connectedness. Near `p ∈ S` tarentin gives `a < p`
with `J⁺(a)` a neighbourhood of `p`; along a causal curve from `p` to `x ∉ S`, `a` lies in `K⁻` of
the last point `q` of `S`, so `J⁺(a)` is a neighbourhood of `q` and `a ≤ w ≪ c(t) ≤ x` just
after `q`. -/
theorem KPastDenseOn.of_tarentin [FirstCountableTopology M] (hT : C.Tarentin) (hc : C.IsCausal)
    (hP : C.PushUp) (hC : C.CausallyArcConnected) (hZ : C.StronglyTarentinPastOff S)
    (hI : C.ChronalPastEmptyOn S) (hK : C.KPastOn S) : C.KPastDenseOn S := by
  intro p hp x hpx
  by_cases hxS : x ∈ S ∧ p ≠ x
  · refine subset_closure ?_
    rw [hK x hxS.1]
    exact ⟨by simpa using hpx, by simpa using hxS.2⟩
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨a, haN, b, -, hab⟩ := hT p N hN
  have hap : C.le ⊤ a p := (mem_diamond.1 (openDiamond_subset_diamond hab)).1
  have hapn : C.Jplus ⊤ {a} ∈ 𝓝 p :=
    mem_of_superset (mem_interior_iff_mem_nhds.1 hab) inter_subset_right
  -- `p ∉ K⁻(p)`, so `J⁺(p)` is not a neighbourhood of `p`
  have hne : a ≠ p := by
    rintro rfl
    have ha : a ∈ C.Kminus ⊤ {a} := by
      refine mem_Kminus_singleton.2 fun u hu => ?_
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hu.eventually hapn)
      refine ⟨n₀, mem_interiorWithin.2 ⟨by simpa using C.le_refl (U := ⊤) (x := a) trivial, ?_⟩⟩
      refine mem_of_superset self_mem_nhdsWithin fun y hy => ⟨hy, ?_⟩
      simp only [mem_iInter]
      intro n hn
      have hau : C.le ⊤ a (u n) := by simpa using hn₀ n hn
      have hya : C.le ⊤ y a := by simpa using hy
      simpa using C.le_trans hya hau
    rw [hK a hp] at ha
    exact ha.2 rfl
  refine ⟨a, haN, ?_⟩
  by_cases hx : x ∈ S
  · obtain rfl : p = x := by_contra fun h => hxS ⟨hx, h⟩
    rw [hK p hp]
    exact ⟨by simpa using hap, by simpa using hne⟩
  rw [hP.Kminus_eq_Iminus (hZ x hx)]
  -- the last point of `S` on a causal curve from `p` to `x`
  obtain ⟨c, hcc, rfl, rfl⟩ := (hC ⊤ le_rfl p x).1.1 hpx
  have hcont : ContinuousOn c (Icc 0 1) := hcc.continuousOn C.isRelFamily_le
  set F : Set ℝ := Icc 0 1 ∩ c ⁻¹' S with hF
  have hFc : IsClosed F := hcont.preimage_isClosed_of_isClosed isClosed_Icc (hI.isClosed hZ)
  have hbdd : BddAbove F := ⟨1, fun t ht => ht.1.2⟩
  have hFm : sSup F ∈ F := hFc.csSup_mem ⟨0, left_mem_Icc.2 zero_le_one, hp⟩ hbdd
  set τ := sSup F
  have hτ1 : τ < 1 := lt_of_le_of_ne hFm.1.2 fun h => hx (h ▸ hFm.2)
  have hpq : C.le ⊤ (c 0) (c τ) := hcc.le_of_le le_rfl hFm.1.1 hFm.1.2
  have haq : a ∈ C.Kminus ⊤ {c τ} := by
    rw [hK _ hFm.2]
    refine ⟨by simpa using C.le_trans hap hpq, fun h => hne ?_⟩
    rw [mem_singleton_iff] at h
    exact hc hap (h ▸ hpq)
  -- just after it the curve is in `Int J⁺(a)`, off `S`
  have hnhds : c ⁻¹' interior (C.Jplus ⊤ {a}) ∈ 𝓝[Icc 0 1] τ :=
    hcont τ hFm.1 (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.2 (Jplus_mem_nhds_of_mem_Kminus haq)))
  have hmono : 𝓝[Ioo τ 1] τ ≤ 𝓝[Icc 0 1] τ :=
    nhdsWithin_mono _ fun t ht => ⟨hFm.1.1.trans ht.1.le, ht.2.le⟩
  haveI : (𝓝[Ioo τ 1] τ).NeBot := left_nhdsWithin_Ioo_neBot hτ1
  obtain ⟨t, hta, ht⟩ := Filter.nonempty_of_mem (inter_mem (hmono hnhds) self_mem_nhdsWithin)
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hFm.1.1.trans ht.1.le, ht.2.le⟩
  have htS : c t ∉ S := fun h => absurd (le_csSup hbdd ⟨ht01, h⟩) (not_le.2 ht.1)
  obtain ⟨w, hw, hwa⟩ := hZ _ htS _ (isOpen_interior.mem_nhds hta)
  have haw : C.le ⊤ a w := by simpa using interior_subset hwa
  have hwt : C.lt ⊤ w (c t) := by simpa using hw
  have htx : C.le ⊤ (c t) (c 1) := hcc.le_of_le ht01.1 ht01.2 le_rfl
  simpa using hP.lt_of_lt_of_le (hP.lt_of_le_of_lt haw hwt) htx

end Causality

end Causal
