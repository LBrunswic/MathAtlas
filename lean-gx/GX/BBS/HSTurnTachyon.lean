import GX.BBS.HSSideLocal
import GX.BBS.HSTachyonCycle
import GX.BBS.HSDeSitterSideFullTurn

/-!
# The developing map from the de Sitter side is onto, with tachyons positive of record in the region

Research target `T-bbs-ds-turn-tachyon` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N66 § 3), the de Sitter half of the case « `C′` is a circle of photons » of `bbsprop:hyphyp`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2148) when `T` contains space-like singularities. **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> Besides, as affine lines, they are complete affine lines,
> meaning that they still develop onto the entire geodesic $\{ \ast \} \times (\R\PP^1 \setminus \{ \ast \})$. (l.2108–2109)
>
> Let $L_{1}$ be a leaf of $\cF_{1}$ corresponding, by the reverse surgery, to $L'_{1}$. We can assume
> without loss of generality that $L_{1}$ contains no singularity. (l.2140–2141)
>
> There is a natural identification between $L_{1}$ and $L'_{1}$, and since all light-like singularities and tachyons in
> $T \cup C$ are positive, \textit{the deviation of $f$ with respect to $f'$ is in the past direction,} (l.2142–2143)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `ε = ±1` the foliation, `S₂ = sTwo A` the points with a link at a point of `dS²`, of degree `2`; `p ⇝ q` is `ExtRel A ε p q`, the oriented `ε`-leaves continued through `S₂` (`GX.BBS.HSLeafExtended`); « extended » leaves are these. `b` is a sign, `true` for the future; `ℝP̃¹ = ℝ`,
`G̃ = GTilde`. `(E, D)` is a de Sitter-side pair `GX.DeSitterSide.IsSidePair A T Z b E D`: `E : ℝ → Z` a periodic covering, `D : ℝ → ℝ` continuous, reading the ends on `Z` of the leaves of the regular part. « Positive of record » is `IsPositiveGlueAt`.

* **The theorem** `turn_tachyon`, from the hypotheses one by one; `Hyps A T Z b` puts them together and `Hyps.surjective` is the theorem from it. `Σ` compact, no photon of degree `≥ 4`; `T ∈ A.dsRegions` contains no closed causal curve and, for `ε = ±1`, no closed extended `ε`-leaf (`¬ HasClosedExtLeafIn A ε T`); every point of `T ∩ 𝒮` is in `S₂` and positive of record;
  no isolated photon in `frontier T`; `Z` a component of the non-isolated photons, a circle, with a point of sign `b` in `closure T`. Then a pair exists, and `D` is onto for **every** pair.
* **One leaf** `Hyps.turn`, future form (`b = true`; `Hyps.signed` reduces to it). For `a` such that `E a` is the end of the extended future `ε`-half-leaf of no point of `T ∩ S₂`: the leaf `c` over `a` (`WholeLeaf`), which avoids `S₂`; the continuous `β` such that the extended `(−ε)`-half-leaf of `c s` ends at `E (β s)`; the label `lam` developed along `c` (`DevAlong`), `ε lam` strictly increasing
  from `ε D a − 1`, the limit at `−∞`; the jumps (`JumpAt`) and `ε D (β s) ≤ ε lam s` for all `s`.
* **(A) The lemma on `ℝ`** `le_of_jumps`. No geometry, no list, no finiteness: `JumpAt` at each point of `ℝ`, and `mu = lam` near `+∞`, give `ε mu ≤ ε lam`.
* **(B) The jump** `jumpAt`: near each `s`, `D ∘ β = Γ₋ ∘ lam` before and `Γ₊ ∘ lam` after, `Γ₋, Γ₊ ∈ G̃`, `ε Γ₋ ≤ ε Γ₊` between `ε D a − 1` and `ε lam s`. It uses `exists_transport_spreads`: `GX.CycleReturn.exists_transport` with `Spreads`, the position of `G₋` and `G₊` on the leaf, for a chain through any number of points of `S₂` positive of record; and `label_le_of_past`, which translates
  « to the past on the `(−ε)`-line » into the `ε`-labels.
* **The label** `exists_devAlong` (existence), `DevAlong.strictMono`, `DevAlong.tendsto_bdAngle`, `DevAlong.turn`: `GX.DeSitterSideFullTurn.Between.turn` for the label developed along the leaf instead of `D ∘ β`; the past end of the leaf may be a singular photon.
* **The antipodal structure** `sTwo_neg`, `isPositiveGlue_neg`, `isPositiveGlueAt_neg`, `hasClosedExtLeafIn_neg`, `no_ccc_neg`, `Hyps.signed`: the hypotheses hold for `A⁻` when they do for `A`.
* **Instances**, both signs `b`. `instance_spacelike`: the suspension of a circle of type `.spacelike false 2`, both apices in `T ∩ S₂`, of non-trivial holonomy, positive of record. `instance_suspension`: every circle of degree `2` over a point of `dS²`, positive of record. `instance_hsPt`: `HS²` with a point of `dS²` declared singular (trivial holonomy). In each all the hypotheses hold, a pair exists
  and every `D` is onto. `exists_circle_of_hypotheses`: that the photons beside `T` in these suspensions form a circle.

## Proof

*The label.* `c` is a regular leaf, so its development is an arc of an `ε`-line of `dS²`. The element that reads the `ε`-leaves near `c s` is unique (`GX.SideLocal.NearSide.reads_unique`) and locally constant; pulled back by it, the `(−ε)`-direction at `c s` is a continuous map to `∂ℍ²₊`, lifted to `lam`. It turns in the direction `ε`, is never `D a` modulo `ℤ`, tends to `D a` at the end on `Z` and
returns to `D a` modulo `ℤ` at the other end; so `ε lam` runs from `ε D a − 1` to `ε D a`. Near `Z` it is `D ∘ β`.

*The jump.* Let `y = c s₀`. The extended `(−ε)`-half-leaf of `y` meets finitely many points of `S₂`, possibly none, and arrives near `E (β s₀)`. The points of `c` before `y` are on its past side, those after on its future side. The two sides are transported by `G₋`, `G₊`, and near the end one element reads `D`. So `κ = Γ₋⁻¹ Γ₊` fixes `v = lam s₀`, and moves to the past the points of the
`(−ε)`-line of `y` that are before `y`. These have the `ε`-labels between `D a` and `v + ε`; along that line `ε` times the label decreases. Hence `ε κ z ≥ ε z` for `z` there, that is, modulo `ℤ`, for `ε D a − 1 ≤ ε z ≤ ε v`. Only `y` is used, not where the second fixed point of `κ` is.

*The induction.* Say that `s` is good if the element that serves just before `s` moves nothing up between `ε w − 1` and `ε lam s`. The points near `+∞` are good (`Γ = 1`). Let `m` be the supremum of the points that are not good. The element just after `m` serves just before some `t > m`, so it moves nothing up; by the inequality at `m` neither does the element just before `m`, and it serves for the points
just before `m`: these are good, a contradiction. No order on the tachyons is needed.

*The end.* `inf (ε D ∘ β) ≤ ε D a − 1`, for `a` in a dense set, for both `ε`; then as in `GX.DeSitterSideFullTurn.Between.surjective`.

## Hypothesis checklist

| roadmap (T-bbs-ds-turn-tachyon) / l.2056–2148 | here |
|---|---|
| « `A` a singular HS-surface on a compact `M` » | ✓ carried |
| « no photon of degree `≥ 4` » (l.1116: a clause of « causal ») | ✓ carried, for all the photons of `Σ` |
| « `T ∈ A.dsRegions` with no closed causal curve contained in `T` » (l.2044) | ✓ carried; without it `D` need not be onto, `GX.SideLocal.instance_torus`: there `𝒮 = ∅`, and that the other hypotheses hold is compiled in `lean-gx/campaign/T-bbs-ds-side-tachyon/AUDIT-1.json`, `probe_torus` |
| « `¬ HasClosedExtLeafIn A ε T` for `ε = ±1` » | ✓ carried; **not printed**; a theorem if every point of `T ∩ S₂` has a link of non-trivial holonomy (`GX.TachyonCycle.noClosedExtLeafIn_surface`) |
| « every point of `T ∩ A.sing` in `S₂` » | ✓ carried; **not printed** (SCOPE (b)) |
| « and satisfying `IsPositiveGlueAt` » (l.2022–2024, l.2142) | ✓ carried, for the points of `T` only; nothing is asked of the sign of the points of `Z` |
| « no isolated photon in `frontier T` » (l.2069–2070) | ✓ carried; used, for the past end of the leaf; without it `D` need not be onto, `GX.DeSitterSideFullTurn.isolated_needed`, where `T ∩ 𝒮 = ∅` |
| « `Z ∈ nonisolatedComponents A.photonPart` homeomorphic to `Circle` with a point of sign `b` in `closure T` » | ✓ carried |
| « `D` is onto for every de Sitter-side pair `(E, D)` of `Z`, `T`, `b` » | ✓ and one exists |
| « the suspension of a space-like circle of degree 2 positive of record, both apices in `T` », « `HS²` with a declared point » | ✓ `instance_spacelike`, `instance_hsPt` |
| connected (l.1862), « regularization » (l.2074–2096), light-like points of `Z` positive (l.2142) | ⚠ not used |

## SCOPE (disclosed)

* **(a) What is missing from `bbsprop:hyphyp`.** Neither the hyperbolic region `H` nor « `H̄` is not homeomorphic to the disk » appears. The conclusion is on the structure of `Z` from the de Sitter side; the passage to the hyperbolic side is `GX.SideLocal.Hyps.surjective_of_positiveGlue`, and from there to a disc `GX.HypDegreeZero.isOpenDisk_of_surjective`. That causality puts the singular points of `T` in the
  list above, that no extended leaf is closed, and the shape of `T` are not here either: see `GX.BBS.HSMisnerNear`, `GX.BBS.HSTachyonCycle` and `GX.BBS.HSRegionShapesTachyon`. With them the proposition, for a closed connected causal surface positive in the convention of record all of whose points of `S₂`
  have a link of non-trivial holonomy (DEC-323), is `GX.HyphypTachyon.hyphypConcl_of_hyps`; for all the pairs `(T, H)`, `GX.HyphypTachyon.forall_disc_or_concl`.
* **(b) BTZ-like points in `T`** are excluded: `T` has then another end than `Z` which is not a photon. Whether `D` is onto is not decided here.
* **(c) Signs.** OQ-179 is not used here (it is answered since, DEC-388). The theorem is for the convention of record. For the literal convention nothing is stated: at a point of `S₂` of non-trivial holonomy the inequality of the jump comes from `c ≥ 1` in `GX.CycleReturn.PassFactor`, which is there `c < 1`.
* **(d) The paper's proof is not followed.** There is no regularisation, no return map, no `T′`, no model `W/⟨γ₀⟩`. That `ε D ∘ β ≤ ε lam` is « the deviation of `f` with respect to `f′` is in the past direction » is a reading: `lam` is what the end would be without the points of `S₂`.
* **(e) `JumpAt`** does not say that `Γ₋ ≠ Γ₊` at the leaves through a point of non-trivial holonomy, nor that `Γ₋ = Γ₊` elsewhere, and `β` is not stated to be monotone. None is needed. The jumps are not claimed to be finitely many.
* **(f) The leaves of the pairs** are those of the regular part (`IsSidePair`), those of `β` are extended.
* **(g) The instances.** None has a light-like point of `Z` together with a tachyon in `T`, nor two tachyons on one leaf: neither is claimed. For `instance_suspension` with trivial holonomy the two apices are regular points declared singular.
* **(h) Repeated proofs.** `DevAlong.*` and `Hyps.exists_leaf` follow `GX.DeSitterSideFullTurn.Between.*`; `exists_circle_of_hypotheses` and the lemmas before it were compiled in the audit of T-bbs-ext-leaf-product, `Spreads`, `Spreads.trans`, `smul_isoCurve_of_fix`, `exists_transport_spreads` in that of T-bbs-cycle-return.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSSideLocal`, `GX.BBS.HSTachyonCycle` (and through it `HSCycleReturn`, `HSExtLeafProduct`), `GX.BBS.HSDeSitterSideFullTurn`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.RegionAnnulus GX.SingularHSStructure
open GX.ConeRecutCircle (lor)

namespace GX.TurnTachyon

/-! ## 1. The lemma on `ℝ`: a label and its image, with jumps -/

section Real

variable {ε w : ℝ} {lam mu : ℝ → ℝ} {s s₁ : ℝ}

/-- **The jump of `mu` against `lam` at `s`.** `mu = Γ₋ ∘ lam` just before `s` and `mu = Γ₊ ∘ lam` just after, `s` included in both, with `Γ₋, Γ₊ ∈ G̃`; and, in the order of `ℝ` multiplied by `ε`, `Γ₋ ≤ Γ₊` between `ε w − 1` and
`ε lam s`. In the geometry `w` is the label of the leaf `c`, `lam` the label of the `(−ε)`-leaf of `c s` developed along `c`, `mu` that of its end on `Z`. -/
def JumpAt (ε w : ℝ) (lam mu : ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ Γm Γp : GTilde, (∀ᶠ s' in 𝓝[≤] s, mu s' = Γm (lam s')) ∧ (∀ᶠ s' in 𝓝[≥] s, mu s' = Γp (lam s')) ∧
    ∀ z, ε * w - 1 ≤ ε * z → ε * z ≤ ε * lam s → ε * Γm z ≤ ε * Γp z

/-- An element of `G̃` that carries `lam` to `mu` on an interval is unique; `lam` continuous, `ε lam` strictly increasing. -/
theorem eq_of_Ioo (hlc : Continuous lam) (hl : StrictMono fun s => ε * lam s) {Γ Γ' : GTilde} {u v : ℝ} (huv : u < v)
    (h : ∀ s ∈ Ioo u v, mu s = Γ (lam s)) (h' : ∀ s ∈ Ioo u v, mu s = Γ' (lam s)) : Γ = Γ' := by
  have hi : Function.Injective lam := fun x y hxy => hl.injective (by simp only [hxy])
  have hO : IsOpenMap lam := SideLocal.isOpenMap_of_locally_injOn hlc fun a => ⟨univ, univ_mem, hi.injOn⟩
  refine GTilde.eq_of_eqOn (hO _ isOpen_Ioo) ((nonempty_Ioo.2 huv).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [← h s hs, h' s hs]

/-- **The lemma on `ℝ`.** `lam` continuous, `ε lam` strictly increasing and `≥ ε w − 1`; `mu = lam` from `s₁` on; at every point a jump (`JumpAt`), which may be trivial. Then `ε mu ≤ ε lam` everywhere. Nothing is asked of the set of the points where `Γ₋ ≠ Γ₊`: by hand, `JumpAt` implies that
they are isolated, and they could accumulate at `−∞`. `mu` is not asked to be continuous or monotone. -/
theorem le_of_jumps (hlc : Continuous lam) (hl : StrictMono fun s => ε * lam s)
    (h1 : ∀ s, s₁ ≤ s → mu s = lam s) (hJ : ∀ s, JumpAt ε w lam mu s) (hw : ∀ s, ε * w - 1 ≤ ε * lam s) (s : ℝ) :
    ε * mu s ≤ ε * lam s := by
  -- every element that serves on the left of `s` moves nothing up, between `ε w - 1` and `ε lam s`
  let P : ℝ → Prop := fun s => ∀ Γ : GTilde, (∀ᶠ s' in 𝓝[≤] s, mu s' = Γ (lam s')) →
    ∀ z, ε * w - 1 ≤ ε * z → ε * z ≤ ε * lam s → ε * Γ z ≤ ε * z
  have left : ∀ {s : ℝ} {Γ : GTilde}, (∀ᶠ s' in 𝓝[≤] s, mu s' = Γ (lam s')) → ∃ u < s, ∀ s' ∈ Ioc u s, mu s' = Γ (lam s') := fun {s Γ} h => by
    obtain ⟨u, hu, h'⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 h
    exact ⟨u, hu, fun s' hs' => h' hs'⟩
  have right : ∀ {s : ℝ} {Γ : GTilde}, (∀ᶠ s' in 𝓝[≥] s, mu s' = Γ (lam s')) → ∃ u > s, ∀ s' ∈ Ico s u, mu s' = Γ (lam s') := fun {s Γ} h => by
    obtain ⟨u, hu, h'⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h
    exact ⟨u, hu, fun s' hs' => h' hs'⟩
  have key : ∀ s, P s := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀⟩ := hcon
    have hlate : ∀ s, s₁ < s → P s := fun s hs Γ h z _ _ => by
      obtain ⟨u, hu, h2⟩ := left h
      obtain rfl : Γ = 1 := eq_of_Ioo hlc hl (max_lt hu hs) (fun s' hs' => h2 s' ⟨(le_max_left _ _).trans_lt hs'.1, hs'.2.le⟩)
        fun s' hs' => by rw [GTilde.one_apply]; exact h1 s' ((le_max_right _ _).trans hs'.1.le)
      rw [GTilde.one_apply]
    set S : Set ℝ := {s | ¬ P s} with hS
    have hbdd : BddAbove S := ⟨s₁, fun s hs => not_lt.1 fun h => hs (hlate s h)⟩
    have hlub := isLUB_csSup (⟨s₀, hs₀⟩ : S.Nonempty) hbdd
    set m := sSup S
    have hafter : ∀ s, m < s → P s := fun s hs => by
      by_contra h
      exact absurd (hlub.1 h) (not_le.2 hs)
    obtain ⟨Γm, Γp, hm, hp, hmp⟩ := hJ m
    obtain ⟨u, hu, hu'⟩ := left hm
    obtain ⟨v, hv, hv'⟩ := right hp
    have hgood : ∀ z, ε * w - 1 ≤ ε * z → ε * z ≤ ε * lam m → ε * Γm z ≤ ε * z := fun z hz hz' => by
      obtain ⟨t, ht⟩ := exists_between hv
      refine (hmp z hz hz').trans (hafter t ht.1 Γp ?_ z hz (hz'.trans (hl ht.1).le))
      exact mem_nhdsLE_iff_exists_Ioc_subset.2 ⟨m, ht.1, fun s' hs' => hv' s' ⟨hs'.1.le, hs'.2.trans_lt ht.2⟩⟩
    obtain ⟨t, htS, ht⟩ := hlub.exists_between hu
    refine htS fun Γ h z hz hz' => ?_
    obtain ⟨u', hu1, hu2⟩ := left h
    obtain rfl : Γ = Γm := eq_of_Ioo hlc hl (max_lt hu1 ht.1) (fun s' hs' => hu2 s' ⟨(le_max_left _ _).trans_lt hs'.1, hs'.2.le⟩)
      fun s' hs' => hu' s' ⟨(le_max_right _ _).trans_lt hs'.1, hs'.2.le.trans ht.2⟩
    exact hgood z hz (hz'.trans (hl.monotone ht.2))
  obtain ⟨Γm, -, hm, -, -⟩ := hJ s
  obtain ⟨u, hu, h⟩ := left hm
  rw [h s ⟨hu, le_rfl⟩]
  exact key s Γm hm _ (hw s) le_rfl

end Real

/-! ## 2. From the order on a `(−ε)`-line of `dS²` to the order of the `ε`-labels -/

section Labels

local notation "𝕄" => Causal.Minkowski 2

variable {ε : ℝ}

/-- Two numbers that differ by an integer `n`, and are, multiplied by `ε = ±1`, in one open interval of length `1`, are equal: `n = 0`. -/
theorem int_zero {ε : ℝ} (hε : ε ^ 2 = 1) {x y c : ℝ} {n : ℤ} (h : x = y + n) (hx : c < ε * x ∧ ε * x < c + 1)
    (hy : c < ε * y ∧ ε * y < c + 1) : n = 0 := by
  refine AnnulusFullTurn.int_eq_zero_of_abs ?_
  have h1 : ε * x - ε * y = ε * n := by rw [h]; ring
  have h2 : |ε * (n : ℝ)| = |(n : ℝ)| := by
    rcases eq_one_or_neg_one hε with rfl | rfl <;> simp
  rw [← h2, ← h1]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- A continuous `g` that is never equal to `v` modulo `ℤ`, and is between `v` and `v + ε` at one point, is between them everywhere. -/
theorem mem_interval (hε : ε ^ 2 = 1) {g : ℝ → ℝ} (hg : Continuous g) {v : ℝ} (hne : ∀ t, ∀ n : ℤ, g t ≠ v + n) {t₀ : ℝ}
    (h0 : ε * v < ε * g t₀ ∧ ε * g t₀ < ε * v + 1) (t : ℝ) : ε * v < ε * g t ∧ ε * g t < ε * v + 1 := by
  have hεε : ε * ε = 1 := by rw [← sq]; exact hε
  have hgc : Continuous fun t => ε * g t := continuous_const.mul hg
  have hpc : IsPreconnected (range fun t => ε * g t) := isPreconnected_range hgc
  have hno : ∀ k : ℤ, ε * v + k ∉ range fun t => ε * g t := by
    rintro k ⟨t', ht'⟩
    obtain ⟨m, hm⟩ := exists_int_mul_eq hε k
    refine hne t' m ?_
    simp only at ht'
    calc g t' = ε * (ε * g t') := by rw [← mul_assoc, hεε, one_mul]
      _ = v + m := by rw [ht', mul_add, ← mul_assoc, hεε, hm, one_mul]
  constructor
  · by_contra h
    refine hno 0 ?_
    rw [Int.cast_zero, add_zero]
    exact hpc.Icc_subset (mem_range_self t) (mem_range_self t₀) ⟨not_lt.1 h, h0.1.le⟩
  · by_contra h
    refine hno 1 ?_
    rw [Int.cast_one]
    exact hpc.Icc_subset (mem_range_self t₀) (mem_range_self t) ⟨h0.2.le, not_lt.1 h⟩

/-- **From the order on the `(−ε)`-line to the order of the `ε`-labels.** `σ ∈ dS²` with labels `w` (`ε`) and `v` (`−ε`), `ε v ∈ ]ε w − 1, ε w[`; `κ ∈ G̃` fixes `v`, and the element of `SO₀(1,2)` under it moves every point `τ ≤ σ` of the `(−ε)`-line of `σ` to the past (or fixes it). Then `ε κ z ≥ ε z`
for `ε w − 1 ≤ ε z ≤ ε v`: along this line, to the future, `ε` times the `ε`-label decreases, and the points before `σ` have the labels between `w` and `v + ε`. The other fixed points of `κ` are not used. -/
theorem label_le_of_past (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {w v : ℝ}
    (hw : isoField ε σ = (bdAngle w : HS 2)) (hv : isoField (-ε) σ = (bdAngle v : HS 2))
    (hvw : ε * w - 1 < ε * v ∧ ε * v < ε * w) {κ : GTilde} (hκv : κ v = v)
    (hκ : ∀ τ ∈ isoLeaf (-ε) σ, DSLe τ σ → DSLe (lor κ • τ) τ) {z : ℝ} (hz : ε * w - 1 ≤ ε * z) (hz' : ε * z ≤ ε * v) :
    ε * z ≤ ε * κ z := by
  have hε' := neg_sq_eq_one hε
  have hεε : ε * ε = 1 := by rw [← sq]; exact hε
  rcases hz'.eq_or_lt with he | hlt
  · have : z = v := by
      calc z = ε * (ε * z) := by rw [← mul_assoc, hεε, one_mul]
        _ = v := by rw [he, ← mul_assoc, hεε, one_mul]
    rw [this, hκv]
  set S : HS.piece 2 .deSitter := ⟨σ, hσ⟩ with hS
  obtain ⟨g₁, hgc, hgm, hg⟩ := exists_continuous_bdAngle_isoCurve hε' S
  have hlab : ∀ t, isoField ε (isoCurve (-ε) σ t) = (bdAngle (g₁ t) : HS 2) := fun t => by
    have := AnnulusFullTurn.isoField_neg_eq hε' (isoCurvePt hε' S t)
    rw [neg_neg] at this
    rw [← hg]; exact this
  obtain ⟨n, hn⟩ : ∃ n : ℤ, g₁ 0 = w + n := by
    have := hlab 0
    rw [isoCurve_zero, hw] at this
    exact bdAngle_eq_bdAngle_iff.1 (Subtype.ext this.symm)
  set g : ℝ → ℝ := fun t => g₁ t - n with hgdef
  have hg0 : g 0 = w := by simp only [hgdef]; rw [hn]; ring
  have hgc' : Continuous g := hgc.sub continuous_const
  have hb : ∀ t, isoField ε (isoCurve (-ε) σ t) = (bdAngle (g t) : HS 2) := fun t => by
    rw [hlab, bdAngle_eq_bdAngle_iff.2 ⟨n, show g₁ t = g t + n by simp only [hgdef]; ring⟩]
  have hgm' : ∀ {t t'}, t ≤ t' → ε * g t' ≤ ε * g t := fun {t t'} h => by
    have := hgm.monotone h
    simp only [hgdef] at this ⊢
    linarith
  have hconst : ∀ t, isoField (-ε) (isoCurve (-ε) σ t) = (bdAngle v : HS 2) := fun t => by
    rw [AnnulusFullTurn.isoField_isoCurve hε' hσ, hv]
  have hne : ∀ t, ∀ m : ℤ, g t ≠ v + m := fun t m h => by
    refine AnnulusFullTurn.isoField_ne hε (isoCurve_mem_deSitter hε' hσ t) ?_
    rw [hb, hconst, bdAngle_eq_bdAngle_iff.2 ⟨m, h⟩]
  have hI : ∀ t, ε * v < ε * g t ∧ ε * g t < ε * v + 1 :=
    mem_interval hε hgc' hne (t₀ := 0) (by rw [hg0]; exact ⟨hvw.2, by linarith [hvw.1]⟩)
  -- `κ` keeps the interval
  have hκI : ∀ {x}, ε * v < ε * x ∧ ε * x < ε * v + 1 → ε * v < ε * κ x ∧ ε * κ x < ε * v + 1 := fun {x} hx => by
    have hm := GTilde.strictMono κ
    rcases eq_one_or_neg_one hε with rfl | rfl
    · simp only [one_mul] at hx ⊢
      have h1 := hm hx.1; rw [hκv] at h1
      have h2 := hm hx.2
      have h3 := GTilde.map_add_int κ v 1
      rw [Int.cast_one, hκv] at h3
      rw [h3] at h2
      exact ⟨h1, h2⟩
    · simp only [neg_one_mul] at hx ⊢
      have h1 := hm (show x < v by linarith); rw [hκv] at h1
      have h2 := hm (show v + ((-1 : ℤ) : ℝ) < x by push_cast; linarith)
      rw [GTilde.map_add_int κ v (-1), hκv] at h2
      push_cast at h2
      exact ⟨by linarith, by linarith⟩
  -- the point of the line of label `z + ε`
  set z' := z + ε with hz1
  have hzI : ε * v < ε * z' ∧ ε * z' < ε * v + 1 := by
    rw [hz1, mul_add, hεε]; exact ⟨by linarith [hvw.2, hz], by linarith⟩
  obtain ⟨t, ht⟩ : ∃ t, g t = z' := by
    have hneq : (bdAngle z' : HS.piece 2 .bdPlus) ≠ dsLabel (-(-ε)) (neg_sq_eq_one hε') S := fun h => by
      have h1 : isoField (-ε) σ = (dsLabel (-(-ε)) (neg_sq_eq_one hε') S : HS 2) := by
        have h2 := AnnulusFullTurn.isoField_neg_eq (neg_sq_eq_one hε') S
        rw [← h2, neg_neg]
      rw [← h, hv] at h1
      obtain ⟨m, hm⟩ := bdAngle_eq_bdAngle_iff.1 (Subtype.ext h1 : bdAngle v = bdAngle z')
      obtain ⟨k, hk⟩ := exists_int_mul_eq hε m
      rw [hm, mul_add, hk] at hzI
      have h3 : (k : ℝ) < 0 := by linarith [hzI.1]
      have h4 : (-1 : ℝ) < k := by linarith [hzI.2]
      have h3' : k < (0 : ℤ) := by exact_mod_cast h3
      have h4' : (-1 : ℤ) < k := by exact_mod_cast h4
      omega
    obtain ⟨t, ht⟩ := (otherLabelHomeo hε' S).surjective ⟨_, hneq⟩
    have h1 := congrArg Subtype.val ht
    rw [coe_otherLabelHomeo, hg] at h1
    obtain ⟨m, hm⟩ := bdAngle_eq_bdAngle_iff.1 h1
    have h2 : g t = z' + ((m - n : ℤ) : ℝ) := by simp only [hgdef]; rw [hm]; push_cast; ring
    have h3 := int_zero hε h2 (hI t) hzI
    exact ⟨t, by rw [h2, h3]; simp⟩
  have ht0 : t ≤ 0 := by
    by_contra h
    push Not at h
    have h1 := hgm h
    simp only [hn] at h1
    have h2 : ε * z' = ε * g₁ t - ε * n := by rw [← ht]; simp only [hgdef]; ring
    have h3 : ε * z' = ε * z + 1 := by rw [hz1, mul_add, hεε]
    nlinarith
  -- the moved point
  have hτ := isoCurve_mem_isoLeaf (-ε) σ t
  have hle := hκ _ hτ (by
    have := (dsLe_isoCurve_iff hε' hσ (s := t) (s' := 0)).2 ht0
    rwa [isoCurve_zero] at this)
  have hτd := isoCurve_mem_deSitter hε' hσ t
  have hmem : lor κ • isoCurve (-ε) σ t ∈ isoLeaf (-ε) σ := by
    refine (mem_isoLeaf_iff' hε' hσ).2 ⟨(HS.smul_mem_piece_iff _).2 hτd, ?_⟩
    rw [isoField_smul hε' _ hτd, hconst, hv]
    have := ConeRecutCircle.bdPt_apply true κ v
    rw [hκv] at this
    exact this.symm
  obtain ⟨t', ht'⟩ : ∃ t', lor κ • isoCurve (-ε) σ t = isoCurve (-ε) σ t' := ⟨_, (isoCurve_isoParam hε' hσ hmem).symm⟩
  rw [ht'] at hle
  have htt := (dsLe_isoCurve_iff hε' hσ).1 hle
  have h5 : (bdAngle (κ (g t)) : HS 2) = bdAngle (g t') := by
    rw [← hb, ← ht', isoField_smul hε _ hτd, hb]
    exact ConeRecutCircle.bdPt_apply true κ (g t)
  obtain ⟨m, hm⟩ := bdAngle_eq_bdAngle_iff.1 (Subtype.ext h5)
  have h6 := int_zero hε hm (hκI (hI t)) (hI t')
  rw [h6, Int.cast_zero, add_zero, ht] at hm
  have h7 : κ z' = κ z + ε := by
    rcases eq_one_or_neg_one hε with rfl | rfl
    · have := GTilde.map_add_int κ z 1; push_cast at this; exact this
    · have := GTilde.map_add_int κ z (-1); push_cast at this; exact this
  have h8 := hgm' htt
  rw [← hm, ht, h7, hz1, mul_add, mul_add] at h8
  linarith

end Labels

/-! ## 3. The transport along a chain, with the position of the two elements on the leaf -/

section Spreads

open GX.ApexFlowBox GX.LeafExtended GX.TachyonPassage GX.CycleReturn

local notation "𝕄" => Causal.Minkowski 2

/-- An element that fixes `σ ∈ dS²` and multiplies the null vector of its `ε`-leaf by `c` acts on this leaf by `s ↦ c s`. -/
theorem smul_isoCurve_of_fix {ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    {ρ : Causal.Flat.lorentz 2} (hρ : ρ • σ = σ) {c : ℝ}
    (hc : (ρ : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε σ : HS 2) = c • ((isoField ε σ : HS 2) : 𝕄)) (s : ℝ) :
    ρ • isoCurve ε σ s = isoCurve ε σ (c * s) := by
  obtain ⟨m, hm, h1⟩ := HS.exists_coe_smul ρ σ
  rw [hρ] at h1
  have hq := minkQ_pos_of_mem_deSitter hσ
  have h2 : (ρ : 𝕄 ≃ₗ[ℝ] 𝕄) (σ : 𝕄) = m⁻¹ • (σ : 𝕄) := (eq_inv_smul_iff₀ hm.ne').2 h1.symm
  have hm1 : m⁻¹ = 1 := by
    have h3 := Causal.Flat.lorentz.minkB_apply ρ.2 (σ : 𝕄) (σ : 𝕄)
    rw [h2, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_self] at h3
    have h4 : m⁻¹ * m⁻¹ = 1 := mul_right_cancel₀ hq.ne' (by rw [mul_assoc, h3, one_mul])
    nlinarith [inv_pos.2 hm]
  rw [hm1, one_smul] at h2
  rw [coe_isoField_dS hε hσ] at hc
  obtain ⟨k, hk, e1⟩ := coe_isoCurve hε hσ s
  obtain ⟨k', hk', e2⟩ := coe_isoCurve hε hσ (c * s)
  obtain ⟨a, ha, e3⟩ := HS.exists_coe_smul ρ (isoCurve ε σ s)
  rw [e1, map_smul, map_add, map_smul, h2, hc, smul_smul s c, mul_comm s c] at e3
  have e4 : ((ρ • isoCurve ε σ s : HS 2) : 𝕄) = (a * k * k'⁻¹) • ((isoCurve ε σ (c * s) : HS 2) : 𝕄) := by
    rw [e3, e2, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hk'.ne', mul_one]
  have hN : ∀ u : HS 2, ‖(u : 𝕄)‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 u.2
  have h6 := congrArg norm e4
  have hp : 0 < a * k * k'⁻¹ := by positivity
  rw [hN, norm_smul, hN, mul_one, Real.norm_eq_abs, abs_of_pos hp] at h6
  exact Subtype.ext (by rw [e4, ← h6, one_smul])

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x y y' : M} {l : List M}

/-- **`G₊` against `G₋` on the leaf of `a`, `b` a point after `G₋ a`**: `G₊` is before `G₋` up to `a`, and after it from `b` on. -/
def Spreads (ε : ℝ) (Gm Gp : Causal.Flat.lorentz 2) (a b : HS 2) : Prop :=
  DSLe (Gm • a) b ∧ (∀ τ ∈ isoLeaf ε a, DSLe τ a → DSLe (Gp • τ) (Gm • τ)) ∧
    ∀ τ ∈ isoLeaf ε a, DSLe b (Gm • τ) → DSLe (Gm • τ) (Gp • τ)

theorem Spreads.trans (hε : ε ^ 2 = 1) {Gm Gp Gm' Gp' : Causal.Flat.lorentz 2} {a b d : HS 2}
    (hab : Gm • isoField ε a = isoField ε b) (h : Spreads ε Gm Gp a b) (h' : Spreads ε Gm' Gp' b d) :
    Spreads ε (Gm' * Gm) (Gp' * Gp) a d := by
  have ha : a ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff Gm).1 h.1.1
  have hb := h.1.2.1
  have hl : ∀ τ ∈ isoLeaf ε a, Gm • τ ∈ isoLeaf ε b := fun τ hτ => by
    obtain ⟨h1, h2⟩ := (mem_isoLeaf_iff' hε ha).1 hτ
    exact (mem_isoLeaf_iff' hε hb).2 ⟨(HS.smul_mem_piece_iff Gm).2 h1, by rw [isoField_smul hε Gm h1, h2, hab]⟩
  refine ⟨by rw [mul_smul]; exact dsLe_trans ((dsLe_smul_iff Gm').2 h.1) h'.1, fun τ hτ h1 => ?_, fun τ hτ h1 => ?_⟩
  · rw [mul_smul, mul_smul]
    exact dsLe_trans ((dsLe_smul_iff Gp').2 (h.2.1 τ hτ h1))
      (h'.2.1 _ (hl τ hτ) (dsLe_trans ((dsLe_smul_iff Gm).2 h1) h.1))
  · rw [mul_smul] at h1
    rw [mul_smul, mul_smul]
    exact dsLe_trans (h'.2.2 _ (hl τ hτ) h1)
      ((dsLe_smul_iff Gp').2 (h.2.2 τ hτ ((dsLe_smul_iff Gm').1 (dsLe_trans h'.1 h1))))

/-- **`exists_transport`, with the position of the two elements on the leaf**, for points positive of record. -/
theorem exists_transport_spreads (hε : ε ^ 2 = 1) (h : Chain A ε y l y') (hpos : ∀ x ∈ l, A.IsPositiveGlueAt x)
    {e e' : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (hye : y ∈ e.source) (he' : e' ∈ A.atlas) (hye' : y' ∈ e'.source) :
    ∃ (Gm Gp : Causal.Flat.lorentz 2) (cs : List ℝ),
      PassBy (A.IsoFutLeafRel ε) ε 1 e y e' y' Gm ∧ PassBy (A.IsoFutLeafRel ε) ε (-1) e y e' y' Gp ∧
      List.Forall₂ (PassFactor A) l cs ∧
      ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) =
        cs.prod • ((isoField ε (e y) : HS 2) : 𝕄) ∧ Spreads ε Gm Gp (e y) (e' y') := by
  have htr : ∀ a b c, A.IsoFutLeafRel ε a b → A.IsoFutLeafRel ε b c → A.IsoFutLeafRel ε a c :=
    fun _ _ _ h₁ h₂ => isoFutLeafRel_trans h₁ h₂
  induction h generalizing e e' with
  | leaf h =>
    obtain ⟨G, h0, hG⟩ := exists_passBy_leaf hε h he hye he' hye'
    have hy : e _ ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff G).1 h0.1
    refine ⟨G, G, [], hG 1, hG (-1), .nil, ?_, h0, fun τ hτ _ => ?_, fun τ hτ _ => ?_⟩
    · rw [inv_mul_cancel, List.prod_nil, one_smul]; rfl
    all_goals exact dsLe_refl ((HS.smul_mem_piece_iff G).2 (isoLeaf_subset_deSitter hε hy hτ))
  | @pass y x y' hx h h' =>
    have hy := mem_dS he (mem_reg_of_futureEnd hε h) hye
    have hp1 := hpos x (List.mem_singleton_self x)
    have hx' := hx
    obtain ⟨L, _, C, hC, hp, hd⟩ := hx
    obtain ⟨Gm, Gp, c, h1, h2, h3, h4, ⟨σ, hσ, ⟨s1, -⟩, s2, s3, -⟩, h5, h6, h7, -⟩ :=
      exists_passBy hC hp hd hε h h' he hye he' hye'
    have ht : ¬ HasHolonomyAt A x → C.linkType = .trivialHolonomy 2 := fun hn => by
      by_contra hc; exact hn ⟨L, inferInstance, C, hC, hc⟩
    have hf : PassFactor A x c := ⟨h3, fun hn => (h5 (ht hn)).1, fun ⟨_, _, _, h8, h9⟩ _ =>
      h6 (by obtain ⟨_, _, _, h10, h11⟩ := hp1; exact h10.isPositiveGlue hC h11) (by rwa [← hC.linkType_eq h8]),
      fun _ hn => absurd hp1 hn⟩
    have hc1 := hf.one_le hp1
    have hσd : σ ∈ HS.piece 2 .deSitter := s1.2.1
    have hσl : isoField ε σ = isoField ε (e y) := (mem_isoLeaf_iff hε hy hσd).1 hσ
    have hfix : (Gm⁻¹ * Gp) • σ = σ := by rw [mul_smul, ← s2, inv_smul_smul]
    have hact := smul_isoCurve_of_fix hε hσd hfix (c := c) (by rw [hσl]; exact h4)
    have hrep : ∀ τ ∈ isoLeaf ε (e y), ∃ s, τ = isoCurve ε σ s ∧ Gm⁻¹ • Gp • τ = isoCurve ε σ (c * s) := by
      intro τ hτ
      rw [← isoLeaf_eq_of_mem hε hy hσ] at hτ
      refine ⟨isoParam σ τ, (isoCurve_isoParam hε hσd hτ).symm, ?_⟩
      rw [← hact, isoCurve_isoParam hε hσd hτ, mul_smul]
    refine ⟨Gm, Gp, [c], h1, h2, .cons hf .nil, by rw [List.prod_singleton]; exact h4,
      dsLe_trans ((dsLe_smul_iff Gm).2 s1) s3, fun τ hτ h8 => ?_, fun τ hτ h8 => ?_⟩
    · obtain ⟨s, r1, r2⟩ := hrep τ hτ
      have r3 := dsLe_trans h8 s1
      rw [← isoCurve_zero ε σ, r1, isoCurve_zero, ] at r3
      have r4 : s ≤ 0 := (dsLe_isoCurve_iff hε hσd).1 (by rwa [isoCurve_zero])
      rw [← dsLe_smul_iff Gm⁻¹, inv_smul_smul, r2, r1, dsLe_isoCurve_iff hε hσd]
      nlinarith
    · obtain ⟨s, r1, r2⟩ := hrep τ hτ
      have r3 := (dsLe_smul_iff Gm).1 (dsLe_trans s3 h8)
      rw [r1] at r3
      have r4 : 0 ≤ s := (dsLe_isoCurve_iff hε hσd).1 (by rwa [isoCurve_zero])
      rw [← dsLe_smul_iff Gm⁻¹, inv_smul_smul, r2, r1, dsLe_isoCurve_iff hε hσd]
      nlinarith
  | trans h h' ih ih' =>
    obtain ⟨e₀, he₀, hze, -⟩ := (h.mem_reg hε).2
    obtain ⟨Gm, Gp, cs, h1, h2, h3, h4, h5⟩ := ih (fun x hx => hpos x (List.mem_append_left _ hx)) he hye he₀ hze
    obtain ⟨Gm', Gp', cs', h1', h2', h3', h4', h5'⟩ :=
      ih' (fun x hx => hpos x (List.mem_append_right _ hx)) he₀ hze he' hye'
    exact ⟨Gm' * Gm, Gp' * Gp, cs ++ cs', h1.trans htr h1', h2.trans htr h2', List.rel_append h3 h3',
      by rw [List.prod_append]; exact factor_mul h1.1 h4 h4', h5.trans hε h1.1 h5'⟩

end Spreads

/-! ## 4. The label developed along a whole leaf that avoids `S₂` -/

section Leaf

open GX.AnnulusFullTurn (Reads int_eq_zero_of_abs strictMono_of_right eq_of_eventually_smul)
open GX.DeSitterSide (IsSideDev ReadsEnds futureEnd_unique)
open GX.LeafExtended GX.LeafEndsGeneral
open GX.SideLocal (NearSide)

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {ε a w : ℝ} {c : ℝ → M} {β lam : ℝ → ℝ}
  {E : ℝ → Z} {D : ℝ → ℝ}

/-- **A whole `ε`-leaf of the regular part of `T`**, run to the future by `c : ℝ → M`, whose future end is `z`. -/
structure WholeLeaf (A : SingularHSStructure M) (T : Set M) (ε : ℝ) (c : ℝ → M) (z : M) : Prop where
  cont : Continuous c
  mem : ∀ s, c s ∈ T
  reg : ∀ s, c s ∈ A.regDeSitter
  fixed : ∀ s, FutureEnd A ε (c s) z
  rel : ∀ s s', A.IsoFutLeafRel ε (c s) (c s') ↔ s ≤ s'
  onto : ∀ s w, A.IsoFutLeafRel ε (c s) w ∨ A.IsoFutLeafRel ε w (c s) → ∃ s', c s' = w

/-- `c` is injective. -/
theorem WholeLeaf.injective {z : M} (h : WholeLeaf A T ε c z) : Function.Injective c := fun s s' hs => by
  have h1 : A.IsoFutLeafRel ε (c s) (c s) := isoFutLeafRel_refl (h.reg s)
  exact le_antisymm ((h.rel s s').1 (hs ▸ h1)) ((h.rel s' s).1 (by rw [← hs]; exact h1))

/-- `c s → z` as `s → ∞`. -/
theorem WholeLeaf.tendsto_end {z : M} (h : WholeLeaf A T ε c z) : Tendsto c atTop (𝓝 z) := fun V hV => by
  obtain ⟨q, hq, hqV⟩ := ConvergesTo.eventually (h.fixed 0) isoFutLeafRel_trans hV
  obtain ⟨s₁, rfl⟩ := h.onto 0 q (Or.inl hq)
  show ∀ᶠ s in atTop, c s ∈ V
  filter_upwards [eventually_ge_atTop s₁] with s hs
  exact hqV _ ((h.rel _ _).2 hs)

/-- `c s` tends to the past end as `s → −∞`. -/
theorem WholeLeaf.tendsto_past {z z' : M} (h : WholeLeaf A T ε c z) (hz : PastEnd A ε (c 0) z') : Tendsto c atBot (𝓝 z') := fun V hV => by
  obtain ⟨q, hq, hqV⟩ := ConvergesTo.eventually hz (fun h₁ h₂ => isoFutLeafRel_trans h₂ h₁) hV
  obtain ⟨s₁, rfl⟩ := h.onto 0 q (Or.inr hq)
  show ∀ᶠ s in atBot, c s ∈ V
  filter_upwards [eventually_le_atBot s₁] with s hs
  exact hqV _ ((h.rel _ _).2 hs)

/-- **The label of the `(−ε)`-leaves developed along the `ε`-leaf `c` of label `w`**: near every `s`, in every chart `e` at `c s`, one `G ∈ SO₀(1,2)` sends `w` to the end in `dS²` of the `ε`-leaf of `e (c s')`, and `lam s'` to that of its `(−ε)`-leaf. The ends in `M` do not appear. -/
def DevAlong (A : SingularHSStructure M) (ε w : ℝ) (c : ℝ → M) (lam : ℝ → ℝ) : Prop :=
  ∀ s, ∀ e ∈ A.atlas, c s ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ s' in 𝓝 s,
    isoField ε (e (c s')) = G • (bdAngle w : HS 2) ∧ isoField (-ε) (e (c s')) = G • (bdAngle (lam s') : HS 2)

/-- The developed label is never that of the leaf, modulo `ℤ`. -/
theorem DevAlong.ne {z : M} (h : DevAlong A ε w c lam) (hε : ε ^ 2 = 1) (hc : WholeLeaf A T ε c z) (s : ℝ) (n : ℤ) :
    lam s ≠ w + n := fun hn => by
  obtain ⟨e, he, hse, hd⟩ := hc.reg s
  obtain ⟨G, hG⟩ := h s e he hse
  obtain ⟨h1, h2⟩ := hG.self_of_nhds
  refine AnnulusFullTurn.isoField_ne hε hd ?_
  rw [h1, h2, bdAngle_eq_bdAngle_iff.2 ⟨n, hn⟩]

/-- **The point of the leaf in the chart**: near `s`, `e (c s')` is on the line of `e (c s)`, before or after as `ε lam s'` is before or after `ε lam s`. -/
theorem DevAlong.eventually_isoCurve {z : M} (h : DevAlong A ε w c lam) (hε : ε ^ 2 = 1) (hlc : Continuous lam) (hc : WholeLeaf A T ε c z) (s : ℝ)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hse : c s ∈ e.source) :
    ∀ᶠ s' in 𝓝 s, ∃ t, e (c s') = isoCurve ε (e (c s)) t ∧ (t < 0 ↔ ε * lam s' < ε * lam s) ∧ (0 < t ↔ ε * lam s < ε * lam s') := by
  have hd := (A.mem_regDeSitter_iff.1 (hc.reg s)).2 e he hse
  set σ : HS.piece 2 .deSitter := ⟨e (c s), hd⟩ with hσ
  obtain ⟨G, hG⟩ := h s e he hse
  obtain ⟨g, hgc, hgm, hg⟩ := exists_continuous_bdAngle_isoCurve hε σ
  obtain ⟨F, hFc, hFm, hFG⟩ := exists_continuous_strictMono_bdAngle_smul G
  have hec : ContinuousAt (fun s' => e (c s')) s := (e.continuousAt hse).comp hc.cont.continuousAt
  have hpc : ContinuousAt (fun s' => isoParam (e (c s)) (e (c s'))) s :=
    ContinuousAt.comp (g := isoParam (e (c s))) (f := fun s' => e (c s'))
      ((continuousOn_isoParam (e (c s))).continuousAt (HS.isOpen_deSitter.mem_nhds hd)) hec
  have hp0 : isoParam (e (c s)) (e (c s)) = 0 := by
    have := isoParam_isoCurve hε hd 0
    rwa [isoCurve_zero] at this
  have hlab : ∀ s' t, isoField (-ε) (e (c s')) = G • (bdAngle (lam s') : HS 2) → e (c s') = isoCurve ε (e (c s)) t →
      ∃ n : ℤ, F (lam s') = g t + n := fun s' t h1 h' => by
    have h2 : isoField (-ε) (e (c s')) = (bdAngle (g t) : HS 2) := by
      rw [h', ← hg]; exact AnnulusFullTurn.isoField_neg_eq hε (isoCurvePt hε σ t)
    rw [h2, ← coe_smul_piece, hFG] at h1
    exact bdAngle_eq_bdAngle_iff.1 (Subtype.ext h1.symm)
  obtain ⟨n, hn⟩ := hlab s 0 hG.self_of_nhds.2 (by rw [isoCurve_zero])
  have hn1 : ∀ᶠ s' in 𝓝 s, F (lam s') ∈ Metric.ball (F (lam s)) (1 / 2) :=
    (hFc.comp hlc).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
  have hn2 : ∀ᶠ s' in 𝓝 s, g (isoParam (e (c s)) (e (c s'))) ∈ Metric.ball (g 0) (1 / 2) := by
    have : ContinuousAt (fun s' => g (isoParam (e (c s)) (e (c s')))) s := hgc.continuousAt.comp hpc
    exact this.preimage_mem_nhds (by simp only [hp0]; exact Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [hG, hn1, hn2, hc.cont.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hse)] with s' h1 h2 h3 h4
  have hd' := (A.mem_regDeSitter_iff.1 (hc.reg s')).2 e he h4
  set t := isoParam (e (c s)) (e (c s')) with ht
  have hmem : e (c s') ∈ isoLeaf ε (e (c s)) := (mem_isoLeaf_iff hε hd hd').2 (by rw [h1.1, hG.self_of_nhds.1])
  have ht' : e (c s') = isoCurve ε (e (c s)) t := (isoCurve_isoParam hε hd hmem).symm
  obtain ⟨n', hn'⟩ := hlab s' t h1.2 ht'
  rw [Metric.mem_ball, Real.dist_eq] at h2 h3
  rw [hn, hn'] at h2
  obtain rfl : n' = n := by
    have : n' - n = 0 := int_eq_zero_of_abs (by
      push_cast
      have := abs_lt.1 h2; have := abs_lt.1 h3
      exact abs_lt.2 ⟨by linarith, by linarith⟩)
    omega
  have hεF : ∀ {x y : ℝ}, ε * x < ε * y ↔ ε * F x < ε * F y := fun {x y} => by
    rcases eq_one_or_neg_one hε with rfl | rfl
    · simp only [one_mul]; exact hFm.lt_iff_lt.symm
    · simp only [neg_one_mul, neg_lt_neg_iff]; exact hFm.lt_iff_lt.symm
  refine ⟨t, ht', ?_, ?_⟩
  · rw [hεF, hn, hn', mul_add, mul_add, add_lt_add_iff_right]
    exact (hgm.lt_iff_lt (a := t) (b := 0)).symm
  · rw [hεF, hn, hn', mul_add, mul_add, add_lt_add_iff_right]
    exact (hgm.lt_iff_lt (a := 0) (b := t)).symm

/-- **The developed label turns in the direction `ε`** along the leaf: `M` Hausdorff, `lam` continuous and developed along the whole leaf `c`, the future end of which is not a regular de Sitter point. -/
theorem DevAlong.strictMono [T2Space M] {z : M} (h : DevAlong A ε w c lam) (hε : ε ^ 2 = 1) (hlc : Continuous lam) (hc : WholeLeaf A T ε c z)
    (hz : z ∉ A.regDeSitter) : StrictMono fun s => ε * lam s := by
  refine strictMono_of_right (continuous_const.mul hlc) fun s => ?_
  obtain ⟨e, he, hse, hd⟩ := hc.reg s
  have h0 : isoCurve ε (e (c s)) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hse
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((continuous_isoCurve hε hd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h0))
  have htar : ∀ t ∈ Icc 0 (δ / 2), isoCurve ε (e (c s)) t ∈ e.target := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2])
  have hc0 : e.symm (isoCurve ε (e (c s)) 0) = c s := by rw [isoCurve_zero, e.left_inv hse]
  have hδ0 : 0 ≤ δ / 2 := by linarith
  have harc : A.IsoFutLeafRel ε (c s) (e.symm (isoCurve ε (e (c s)) (δ / 2))) := by
    have := isoFutArc_of_isoCurve hε he hd hδ0 htar
    rw [hc0] at this
    exact Relation.TransGen.single this
  obtain ⟨s₁, hs₁⟩ := hc.onto s _ (Or.inl harc)
  have hss : s < s₁ := by
    refine ((hc.rel s s₁).1 (by rw [hs₁]; exact harc)).lt_of_ne fun h => ?_
    rw [← h] at hs₁
    have h1 := congrArg e hs₁
    rw [e.right_inv (htar _ ⟨hδ0, le_rfl⟩)] at h1
    have h2 : isoCurve ε (e (c s)) 0 = isoCurve ε (e (c s)) (δ / 2) := by rw [isoCurve_zero]; exact h1
    have := isoCurve_injective hε hd h2
    linarith
  filter_upwards [Ioo_mem_nhdsGT hss, nhdsWithin_le_nhds (h.eventually_isoCurve hε hlc hc s he hse)] with s' hs' ⟨t', ht', _, h3⟩
  have hstd : A.IsoStdArc ε e (e (c s)) (δ / 2) := ⟨he, hd, hδ0, htar⟩
  rcases mem_arc_or hε (z := z) hz hstd
    (by rw [← hs₁]; exact hc.fixed s₁) (w := c s') (by rw [hc0]; exact (hc.rel _ _).2 hs'.1.le) with ⟨t, ht, h4⟩ | h4
  · have ht0 : t ≠ 0 := by
      rintro rfl
      rw [hc0] at h4
      exact hs'.1.ne (hc.injective h4)
    have : t = t' := isoCurve_injective hε hd (by rw [← ht', ← h4, e.right_inv (htar t ht)])
    exact h3.1 (this ▸ ht.1.lt_of_ne ht0.symm)
  · rw [← hs₁] at h4
    exact absurd ((hc.rel _ _).1 h4) (not_le.2 hs'.2)

/-- `lam` is open, if it is continuous and `ε lam` is strictly increasing. -/
theorem isOpenMap_of_strictMono (hlc : Continuous lam) (hl : StrictMono fun s => ε * lam s) : IsOpenMap lam :=
  SideLocal.isOpenMap_of_locally_injOn hlc fun a => ⟨univ, univ_mem, fun x _ y _ hxy => hl.injective (by simp only [hxy])⟩

/-- **At the other end the developed label returns to `w`**: `z'` the past end of the leaf, a photon near which the antipodal structure has a development of the de Sitter side. -/
theorem DevAlong.tendsto_bdAngle {z z' : M} (h : DevAlong A ε w c lam) (hε : ε ^ 2 = 1) (hlo : IsOpenMap lam)
    (hc : WholeLeaf A T ε c z) (hz : PastEnd A ε (c 0) z') (hzb : z' ∈ PhotonSides.bdPart A.neg true)
    {V : Set M} (hV : V ∈ 𝓝 z') {dev : M → HS 2} (hd : IsSideDev A.neg V dev) :
    Tendsto (fun s => bdAngle (lam s)) atBot (𝓝 (bdAngle w)) := by
  have hε' := neg_sq_eq_one hε
  have hcz := hc.tendsto_past hz
  obtain ⟨s₂, hs₂⟩ := eventually_atBot.1 (hcz.eventually hV)
  have hneg : ∀ s, c s ∈ A.neg.regDeSitter := fun s => by
    rw [SingularHSStructure.regDeSitter_neg]; exact hc.reg s
  have hdd : ∀ s ≤ s₂, dev (c s) ∈ HS.piece 2 .deSitter := fun s hs => hd.mem_deSitter (hs₂ s hs) (hneg s)
  set f : M → HS 2 := fun w => -dev w with hf
  have hfd : ∀ s ≤ s₂, f (c s) ∈ HS.piece 2 .deSitter := fun s hs => neg_mem_deSitter_iff'.2 (hdd s hs)
  let RB : ℝ → Causal.Flat.lorentz 2 → Prop := fun s K =>
    ∀ᶠ s' in 𝓝 s, isoField ε (f (c s')) = K • (bdAngle w : HS 2) ∧ isoField (-ε) (f (c s')) = K • (bdAngle (lam s') : HS 2)
  have hex : ∀ s ≤ s₂, ∃ K, RB s K := by
    intro s hs
    obtain ⟨_, ⟨e, he, rfl⟩, hse, g, hg⟩ := hd.reads (c s) (hs₂ s hs) (hneg s)
    replace hse : c s ∈ e.source := by rwa [SingularHSStructure.negChart_source] at hse
    obtain ⟨G, hG⟩ := h s e he hse
    have hg' : ∀ᶠ w in 𝓝 (c s), e w = g • f w := by
      filter_upwards [hg] with w hw
      have hw' : -(e w) = g • dev w := hw
      rw [hf]; simp only; rw [hs_smul_neg, ← hw', neg_neg]
    refine ⟨g⁻¹ * G, ?_⟩
    filter_upwards [hG, hc.cont.continuousAt.eventually hg', hc.cont.continuousAt.eventually (e.open_source.mem_nhds hse)] with s' h1 h2 h3
    have h4 := (A.mem_regDeSitter_iff.1 (hc.reg s')).2 e he h3
    have h5 : f (c s') = g⁻¹ • e (c s') := by rw [h2, inv_smul_smul]
    rw [h5, isoField_smul hε _ h4, isoField_smul hε' _ h4, h1.1, h1.2, mul_smul, mul_smul]
    exact ⟨rfl, rfl⟩
  have huniq : ∀ {s K K'}, RB s K → RB s K' → K = K' := fun {s _ _} h h' =>
    eq_of_eventually_smul hlo (a := s) (by
      filter_upwards [h, h'] with s' h1 h2
      rw [← h1.2, h2.2])
  obtain ⟨K, hK⟩ := hex s₂ le_rfl
  have hall : ∀ s ≤ s₂, RB s K := fun s hs =>
    (isPreconnected_Iic (a := s₂)).induction₂' (fun x y => ∀ K, RB x K → RB y K) (fun x hx => by
        obtain ⟨K₀, hK₀⟩ := hex x hx
        filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 hK₀)] with y hy
        exact ⟨fun K h => huniq hK₀ h ▸ hy, fun K h => huniq hy h ▸ hK₀⟩)
      (fun x y z _ _ _ h1 h2 K h => h2 K (h1 K h)) self_mem_Iic hs K hK
  have heq := fun s (hs : s ≤ s₂) => (hall s hs).self_of_nhds
  have hdz : dev z' ∈ HS.piece 2 .bdPlus := hd.photon z' (mem_of_mem_nhds hV) hzb
  have hfz : f z' ∈ HS.piece 2 .bdMinus := HS.neg_mem_bdMinus_iff.2 hdz
  have hlimf : Tendsto (fun s => f (c s)) atBot (𝓝 (f z')) := by
    have h1 : Tendsto (fun s => dev (c s)) atBot (𝓝 (dev z')) :=
      (hd.cont z' ⟨mem_of_mem_nhds hV, Or.inr hzb⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hcz, (eventually_le_atBot s₂).mono fun s hs => ⟨hs₂ s hs, Or.inl (hneg s)⟩⟩)
    exact (continuous_neg.tendsto _).comp h1
  have hzc : f z' ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inr hfz))
  have hlim : ∀ η : ℝ, η ^ 2 = 1 → Tendsto (fun s => isoField η (f (c s))) atBot (𝓝 (-(f z'))) := by
    intro η hη
    have hη' := neg_sq_eq_one hη
    have hc : Continuous fun σ : HS.closedDS => (iota (-η) hη' σ : HS 2) :=
      continuous_subtype_val.comp (continuous_iota hη')
    intro V hV
    have h1 : (fun σ : HS.closedDS => (iota (-η) hη' σ : HS 2)) ⁻¹' V ∈ 𝓝 (⟨f z', hzc⟩ : HS.closedDS) := by
      refine hc.continuousAt.preimage_mem_nhds ?_
      rw [iota_of_mem_bdMinus hη' (σ := ⟨f z', hzc⟩) hfz]
      exact hV
    obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype _ _ _).1 h1
    show ∀ᶠ s in atBot, isoField η (f (c s)) ∈ V
    filter_upwards [hlimf.eventually hU, eventually_le_atBot s₂] with s h2 h3
    rw [coe_isoField_eq_iota hη ⟨_, mem_closedDS_of_mem_deSitter (hfd s h3)⟩]
    exact hUV (show (⟨f (c s), mem_closedDS_of_mem_deSitter (hfd s h3)⟩ : HS.closedDS).1 ∈ U from h2)
  have h1 : K • (bdAngle w : HS 2) = -(f z') := by
    refine tendsto_nhds_unique ((tendsto_const_nhds (f := (atBot : Filter ℝ))).congr' ?_) (hlim ε hε)
    filter_upwards [eventually_le_atBot s₂] with s hs
    exact (heq s hs).1.symm
  have h2 : Tendsto (fun s => K • (bdAngle (lam s) : HS 2)) atBot (𝓝 (K • (bdAngle w : HS 2))) := by
    rw [h1]
    refine (hlim (-ε) hε').congr' ?_
    filter_upwards [eventually_le_atBot s₂] with s hs
    exact (heq s hs).2
  have h3 := ((continuous_const_smul K⁻¹).tendsto _).comp h2
  simp only [Function.comp_def, inv_smul_smul] at h3
  exact tendsto_subtype_rng.2 h3

/-- **The full turn of the developed label**: `ε lam` runs in `]ε w − 1, ε w[` and tends to `ε w − 1` at `−∞`. `M` Hausdorff, `lam` continuous and developed along the whole leaf `c`, `lam → w` at `+∞`, the future end of `c` not a regular de Sitter point, its past end `z'` as in `DevAlong.tendsto_bdAngle`. -/
theorem DevAlong.turn [T2Space M] {z z' : M} (h : DevAlong A ε w c lam) (hε : ε ^ 2 = 1) (hlc : Continuous lam)
    (hc : WholeLeaf A T ε c z) (hz : z ∉ A.regDeSitter) (htop : Tendsto lam atTop (𝓝 w))
    (hz' : PastEnd A ε (c 0) z') (hzb : z' ∈ PhotonSides.bdPart A.neg true)
    {V : Set M} (hV : V ∈ 𝓝 z') {dev : M → HS 2} (hd : IsSideDev A.neg V dev) :
    (∀ s, ε * w - 1 < ε * lam s ∧ ε * lam s < ε * w) ∧ Tendsto (fun s => ε * lam s) atBot (𝓝 (ε * w - 1)) := by
  have hεε : ε * ε = 1 := by rw [← sq]; exact hε
  have hm := h.strictMono hε hlc hc hz
  have htop' : Tendsto (fun s => ε * lam s) atTop (𝓝 (ε * w)) := htop.const_mul _
  have hlt : ∀ s, ε * lam s < ε * w := fun s => (hm (lt_add_one s)).trans_le (hm.monotone.ge_of_tendsto htop' _)
  have hno : ∀ s, ε * lam s ≠ ε * w - 1 := fun s he => by
    obtain ⟨n, hn⟩ := exists_int_mul_eq hε (-1)
    refine h.ne hε hc s n ?_
    calc lam s = ε * (ε * lam s) := by rw [← mul_assoc, hεε, one_mul]
      _ = w + n := by rw [he, ← hn, mul_sub, ← mul_assoc, hεε]; push_cast; ring
  have hgt : ∀ s, ε * w - 1 < ε * lam s := fun s => by
    by_contra hle
    obtain ⟨s', hs', h1⟩ := ((eventually_ge_atTop s).and (htop'.eventually (lt_mem_nhds (sub_one_lt (ε * w))))).exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hs' (continuous_const.mul hlc).continuousOn
      (show ε * w - 1 ∈ Icc (ε * lam s) (ε * lam s') from ⟨not_lt.1 hle, h1.le⟩)
    exact hno t ht
  refine ⟨fun s => ⟨hgt s, hlt s⟩, ?_⟩
  have hbdd : BddBelow (range fun s => ε * lam s) := ⟨ε * w - 1, by rintro _ ⟨s, rfl⟩; exact (hgt s).le⟩
  have hbot := tendsto_atBot_ciInf hm.monotone hbdd
  set l := ⨅ s, ε * lam s with hl
  have hl0 : l < ε * w := (ciInf_le hbdd 0).trans_lt (hlt 0)
  have hl1 : ε * w - 1 ≤ l := le_ciInf fun s => (hgt s).le
  have h1 : bdAngle (ε * l) = bdAngle w := by
    refine tendsto_nhds_unique ?_ (h.tendsto_bdAngle hε (isOpenMap_of_strictMono hlc hm) hc hz' hzb hV hd)
    have h2 : Continuous fun x : ℝ => bdAngle (ε * x) :=
      rp1ToBdPlus.continuous.comp (RP1.continuous_proj.comp (by fun_prop))
    refine ((h2.tendsto l).comp hbot).congr fun s => ?_
    show bdAngle (ε * (ε * lam s)) = _
    rw [← mul_assoc, hεε, one_mul]
  obtain ⟨n, hn⟩ := bdAngle_eq_bdAngle_iff.1 h1
  obtain ⟨m, hm'⟩ := exists_int_mul_eq hε n
  have h3 : l = ε * w + m := by
    calc l = ε * (ε * l) := by rw [← mul_assoc, hεε, one_mul]
      _ = _ := by rw [hn, mul_add, hm']
  have h4 : m = -1 := by
    rw [h3] at hl0 hl1
    have h5 : m < (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 0)
    have h6 : (-1 : ℤ) ≤ m := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ m)
    omega
  rw [h3, h4] at hbot
  convert hbot using 2
  push_cast; ring

/-- **The label exists.** `c` a whole `ε`-leaf that ends at `E a`, `β` continuous with `β → a`, and from some point on the `(−ε)`-half-leaf of `c s` ends at `E (β s)` without meeting `S₂`. There is a developed label `lam` along `c`, for `w = D a`, with `lam = D ∘ β` from some point on: there one element reads both
foliations (`GX.SideLocal.NearSide.reads_both`). -/
theorem exists_devAlong [T2Space M] (h : NearSide A T Z) (hε : ε ^ 2 = 1) (hE : IsPeriodicCover E) (hD : Continuous D)
    (hR : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds A T E D η) (hc : WholeLeaf A T ε c (E a)) (hβc : Continuous β)
    (hm : ∀ᶠ s in atTop, FutureEnd A (-ε) (c s) (E (β s))) (hβ : Tendsto β atTop (𝓝 a)) :
    ∃ lam : ℝ → ℝ, Continuous lam ∧ DevAlong A ε (D a) c lam ∧ ∃ s₁, ∀ s, s₁ ≤ s → D (β s) = lam s := by
  have hε' := neg_sq_eq_one hε
  -- the elements that read the `ε`-leaves along `c`
  choose e he hse hd using hc.reg
  choose G hG using fun s => hR ε hε a (c s) (hc.mem s) (hc.fixed s) (e s) (he s) (hse s)
  have hmem : ∀ s, (G s)⁻¹ • isoField (-ε) (e s (c s)) ∈ HS.piece 2 .bdPlus := fun s =>
    (HS.smul_mem_piece_iff _).2 (isoField_mem_bdPlus hε' (hd s))
  set m₀ : ℝ → HS.piece 2 .bdPlus := fun s => ⟨_, hmem s⟩ with hm₀
  -- in one chart
  have hone : ∀ s, ∀ f ∈ A.atlas, c s ∈ f.source → ∀ K, Reads A T (fun a => (E a : M)) D ε f (c s) a K →
      isoField (-ε) (f (c s)) = K • (m₀ s : HS 2) := fun s f hf hsf K hK => by
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible (e s) (he s) f hf) (hse s) hsf
    obtain ⟨g', hg'⟩ := AnnulusFullTurn.reads_chart (T := T) (E := fun a => (E a : M)) (D := D) hf (he s) (hc.reg s) hsf (hse s)
    have h1 := h.reads_unique hε hE hD (hR ε hε) (hc.mem s) (hc.fixed s) (hg' ε hε a K hK) (hG s)
    -- `g'` is `g⁻¹`: compare the two readings in `f`
    have h2 : Reads A T (fun a => (E a : M)) D ε f (c s) a (g * G s) := by
      have hd' := ((e s).continuousAt (hse s)).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds (hd s))
      filter_upwards [hG s, continuousAt_fst.eventually hg, continuousAt_fst.eventually hd'] with x h1 h2 h3 hT hF
      rw [h2, isoField_smul hε g h3, h1 hT hF, mul_smul]
    rw [h.reads_unique hε hE hD (hR ε hε) (hc.mem s) (hc.fixed s) hK h2, hg.self_of_nhds, isoField_smul hε' g (hd s)]
    show _ = (g * G s) • (G s)⁻¹ • _
    rw [mul_smul, smul_inv_smul]
  have hev : ∀ s, ∀ f ∈ A.atlas, c s ∈ f.source → ∃ K, ∀ᶠ s' in 𝓝 s, isoField ε (f (c s')) = K • (bdAngle (D a) : HS 2) ∧
      isoField (-ε) (f (c s')) = K • (m₀ s' : HS 2) := fun s f hf hsf => by
    obtain ⟨K, hK⟩ := hR ε hε a (c s) (hc.mem s) (hc.fixed s) f hf hsf
    refine ⟨K, ?_⟩
    have h1 : ContinuousAt (fun s' => (c s', a)) s := (hc.cont.prodMk continuous_const).continuousAt
    filter_upwards [h1.eventually (eventually_eventually_nhds.2 hK),
      hc.cont.continuousAt.eventually (f.open_source.mem_nhds hsf)] with s' h2 h3
    exact ⟨h2.self_of_nhds (hc.mem s') (hc.fixed s'), hone s' f hf h3 K h2⟩
  have hm₀c : Continuous m₀ := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun s => ?_)
    obtain ⟨K, hK⟩ := hev s (e s) (he s) (hse s)
    have h1 : ContinuousAt (fun s' => K⁻¹ • isoField (-ε) (e s (c s'))) s :=
      (continuous_const_smul K⁻¹).continuousAt.comp (ContinuousAt.comp (g := isoField (-ε)) (f := fun s' => e s (c s'))
        ((continuousOn_isoField hε').continuousAt (HS.isOpen_deSitter.mem_nhds (hd s)))
        (((e s).continuousAt (hse s)).comp hc.cont.continuousAt))
    refine h1.congr ?_
    filter_upwards [hK] with s' h2
    rw [h2.2, inv_smul_smul]; rfl
  -- near the end the label is `D (β s)`
  obtain ⟨N, hN, W, hW, hNW⟩ := h.reads_both hE.isCoveringMap.continuous hε (hR ε hε) a
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 ((hc.tendsto_end.eventually hW).and ((hβ.eventually hN).and hm))
  have hnear : ∀ s, s₁ ≤ s → bdAngle (D (β s)) = m₀ s := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := hs₁ s hs
    obtain ⟨K, hK⟩ := hNW (c s) h1 (hc.reg s) (e s) (he s) (hse s)
    have h4 := hone s (e s) (he s) (hse s) K (hK ε hε a (mem_of_mem_nhds hN))
    have h5 := (hK (-ε) hε' (β s) h2).self_of_nhds (hc.mem s) h3
    refine Subtype.ext (smul_left_cancel K ?_)
    rw [← h4]; exact h5.symm
  have hcov : IsCoveringMap (bdAngle : ℝ → HS.piece 2 .bdPlus) := RP1.isCoveringMap_proj.homeomorph_comp rp1ToBdPlus
  obtain ⟨lam, ⟨hl0, hl⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨m₀, hm₀c⟩ s₁ (D (β s₁)) (hnear s₁ le_rfl)
  have hl' : ∀ s, bdAngle (lam s) = m₀ s := fun s => congrFun hl s
  refine ⟨lam, lam.continuous, fun s f hf hsf => ?_, s₁, fun s hs => ?_⟩
  · obtain ⟨K, hK⟩ := hev s f hf hsf
    exact ⟨K, hK.mono fun s' h1 => ⟨h1.1, by rw [h1.2, hl']⟩⟩
  · exact hcov.eqOn_of_comp_eqOn (isPreconnected_Ici (a := s₁)) (hD.comp hβc).continuousOn lam.continuous.continuousOn
      (fun s' hs' => (hnear s' hs').trans (hl' s').symm) self_mem_Ici hl0.symm hs

/-- `GX.ConeRecutCircle.exists_germ_lift` on one side: two continuous lifts that correspond by one `g ∈ SO₀(1,2)` near `s₀` in `S`, `s₀ ∈ S`, correspond there by one `γ ∈ G̃` over `g`. -/
theorem exists_germ_lift_within {D₁ D₂ : ℝ → ℝ} (h₁ : Continuous D₁) (h₂ : Continuous D₂) {s₀ : ℝ} {S : Set ℝ}
    (hs₀ : s₀ ∈ S) {g : Causal.Flat.lorentz 2} (h : ∀ᶠ s in 𝓝[S] s₀, (bdAngle (D₁ s) : HS 2) = g • (bdAngle (D₂ s) : HS 2)) :
    ∃ γ : GTilde, lor γ = g ∧ ∀ᶠ s in 𝓝[S] s₀, D₁ s = γ (D₂ s) := by
  obtain ⟨γ₀, rfl⟩ := ConeRecutCircle.lor_surjective g
  have hn : ∀ᶠ s in 𝓝[S] s₀, ∃ n : ℤ, D₁ s = γ₀ (D₂ s) + n := by
    filter_upwards [h] with s hs
    have h1 : (bdAngle (γ₀ (D₂ s)) : HS 2) = lor γ₀ • (bdAngle (D₂ s) : HS 2) := ConeRecutCircle.bdPt_apply true γ₀ (D₂ s)
    rw [← h1] at hs
    exact bdAngle_eq_bdAngle_iff.1 (Subtype.ext hs)
  obtain ⟨n, hna⟩ := hn.self_of_nhdsWithin hs₀
  have hc : Continuous fun s => D₁ s - γ₀ (D₂ s) - n :=
    (h₁.sub ((GTilde.continuous γ₀).comp h₂)).sub continuous_const
  have hsmall : ∀ᶠ s in 𝓝 s₀, |D₁ s - γ₀ (D₂ s) - n| < 1 := by
    refine (continuous_abs.comp hc).continuousAt.eventually (isOpen_Iio.mem_nhds ?_)
    show |D₁ s₀ - γ₀ (D₂ s₀) - n| < 1
    rw [hna, add_sub_cancel_left, sub_self, abs_zero]; exact one_pos
  refine ⟨GTilde.delta ^ n * γ₀, ?_, ?_⟩
  · rw [lor, map_mul, map_zpow, GTilde.toPSL_delta, one_zpow, one_mul]; rfl
  · filter_upwards [hn, nhdsWithin_le_nhds hsmall] with s ⟨m, hm⟩ hs
    rw [hm, add_sub_cancel_left, ← Int.cast_sub] at hs
    have := int_eq_zero_of_abs hs
    rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, ← show m = n by omega, hm]

/-! ## 5. The jump at a point of the leaf -/

open GX.CycleReturn GX.TachyonPassage

/-- **The jump at one point of the leaf.** The `(−ε)`-leaf of `c s₀`, continued through the points of `S₂` it meets (none, one or several), ends at `E (β s₀)`. The leaves of the points of `c` just before and just after `c s₀` pass on its two sides, with the elements `G₋`, `G₊` of `exists_transport_spreads`; all the points of
`T ∩ S₂` being positive of record, `D ∘ β` jumps against `lam` as in `JumpAt`. Also supposed: `M` Hausdorff and locally connected, `S₂` finite, `T` a de Sitter region with `GX.SideLocal.NearSide A T Z`; `D` continuous, reading the ends on `Z` of the regular `(−ε)`-half-leaves; `c` a whole leaf, `β` continuous;
`lam` continuous, developed along `c`, with `ε lam` strictly increasing in `]ε w − 1, ε w[`. -/
theorem jumpAt [T2Space M] [LocallyConnectedSpace M] (h : NearSide A T Z) (hT : T ∈ A.dsRegions) (hε : ε ^ 2 = 1)
    (hD : Continuous D) (hR : ReadsEnds A T E D (-ε)) (hpos : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x) (hfin : (sTwo A).Finite) {z : M} (hc : WholeLeaf A T ε c z)
    (hβc : Continuous β) (hm : ∀ s, ExtFutureEnd A (-ε) (c s) (E (β s))) (hlc : Continuous lam) (hdev : DevAlong A ε w c lam)
    (hmono : StrictMono fun s => ε * lam s) (hI : ∀ s, ε * w - 1 < ε * lam s ∧ ε * lam s < ε * w) (s₀ : ℝ) :
    JumpAt ε w lam (fun s => D (β s)) s₀ := by
  have hε' := neg_sq_eq_one hε
  have hbox := sTwo_box (A := A) hε'
  obtain ⟨hzS, p, hpd, hp, hpE⟩ := hm s₀
  replace hp : ExtRel A (-ε) (c s₀) p := hp
  have hpT := (mem_region_iff hε' hT hp).1 (hc.mem s₀)
  obtain ⟨l, hl⟩ := exists_chain hε' (hc.reg s₀) hpd hp
  obtain ⟨e, he, hse, hd⟩ := hc.reg s₀
  obtain ⟨e', he', hpe', hpd'⟩ := id hpd
  obtain ⟨Gm, Gp, -, h1, h2, -, -, hsp⟩ := exists_transport_spreads hε' hl (fun x hx => hpos x (hl.mem_region hε' hT (hc.mem s₀) hx)) he hse he' hpe'
  obtain ⟨G, hG⟩ := hdev s₀ e he hse
  obtain ⟨K, hK⟩ := hR (β s₀) p hpT hpE e' he' hpe'
  obtain ⟨V, hV, N, hN, hVN⟩ := mem_nhds_prod_iff.1 hK
  -- the points near `p` have a regular end
  have hev := eventually_end hε' hpE (h.sink (-ε) hε' (E (β s₀)) (E (β s₀)).2) (hfin.isClosed.isOpen_compl.mem_nhds hzS)
  have hside : ∀ᶠ s in 𝓝 s₀, (s < s₀ → side (-ε) e (c s₀) (c s) = 1) ∧ (s₀ < s → side (-ε) e (c s₀) (c s) = -1) := by
    filter_upwards [hdev.eventually_isoCurve hε hlc hc s₀ he hse] with s ⟨t, ht, h3, h4⟩
    have h5 := sign_cross hε' hd t
    rw [neg_neg] at h5
    have h6 : side (-ε) e (c s₀) (c s) = -SignType.sign t := by
      unfold side
      rw [ht, coe_isoField_dS hε' hd, h5]
    constructor
    · intro hs
      rw [h6, sign_neg (h3.2 (hmono hs))]; rfl
    · intro hs
      rw [h6, sign_pos (h4.2 (hmono hs))]
  -- one side
  have one : ∀ {σ : SignType} {Q : Causal.Flat.lorentz 2}, PassBy (A.IsoFutLeafRel (-ε)) (-ε) σ e (c s₀) e' p Q →
      ∀ᶠ s in 𝓝 s₀, (s = s₀ ∨ side (-ε) e (c s₀) (c s) = σ) → (bdAngle (D (β s)) : HS 2) = (K⁻¹ * Q * G) • (bdAngle (lam s) : HS 2) := by
    intro σ Q hQ
    filter_upwards [hc.cont.continuousAt.eventually (hQ.2 _ (inter_mem hV hev)), hβc.continuousAt.eventually hN, hG] with s h3 h4 h5 h6
    rw [mul_smul, mul_smul, eq_inv_smul_iff, ← h5.2]
    rcases h6 with rfl | h6
    · rw [hQ.1]
      exact (hK.self_of_nhds hpT hpE).symm
    · obtain ⟨q', ⟨hq'V, z', hz'S, -, hz'⟩, hr, -, h7, -⟩ := h3 h6
      have hq'T := h.sat (-ε) hε' (c s) (hc.mem s) q' hr
      have hend : FutureEnd A (-ε) q' (E (β s)) := by
        obtain ⟨-, u, hud, hu, huE⟩ := (extFutureEndOn_iff hε' hbox (.of_leaf hr)).1 (hm s)
        have hq'd := mem_of_futureEnd hε' hz'
        rcases head_or hε' hbox hu hq'd with h8 | ⟨x, hx, h8, -⟩
        · exact LeafSink.futureEnd_of_rel hε' (LeafSink.notMem_regDeSitter_of_sink (h.sink (-ε) hε' _ (E (β s)).2)) h8 huE
        · exact absurd hx (h8.unique hz' ▸ hz'S)
      rw [← h7]
      exact (hVN (mk_mem_prod hq'V h4) hq'T hend).symm
  have hle : ∀ᶠ s in 𝓝[≤] s₀, (bdAngle (D (β s)) : HS 2) = (K⁻¹ * Gm * G) • (bdAngle (lam s) : HS 2) := by
    filter_upwards [nhdsWithin_le_nhds (one h1), nhdsWithin_le_nhds hside, self_mem_nhdsWithin] with s h3 h4 h5
    exact h3 ((mem_Iic.1 h5).eq_or_lt.imp_right h4.1)
  have hge : ∀ᶠ s in 𝓝[≥] s₀, (bdAngle (D (β s)) : HS 2) = (K⁻¹ * Gp * G) • (bdAngle (lam s) : HS 2) := by
    filter_upwards [nhdsWithin_le_nhds (one h2), nhdsWithin_le_nhds hside, self_mem_nhdsWithin] with s h3 h4 h5
    exact h3 ((mem_Ici.1 h5).eq_or_lt.imp Eq.symm h4.2)
  obtain ⟨Λm, hm1, hm2⟩ := exists_germ_lift_within (hD.comp hβc) hlc self_mem_Iic hle
  obtain ⟨Λp, hp1, hp2⟩ := exists_germ_lift_within (hD.comp hβc) hlc self_mem_Ici hge
  refine ⟨Λm, Λp, hm2, hp2, fun x hx hx' => ?_⟩
  have hv : Λm (lam s₀) = Λp (lam s₀) := (hm2.self_of_nhdsWithin self_mem_Iic).symm.trans (hp2.self_of_nhdsWithin self_mem_Ici)
  set κ : GTilde := Λm⁻¹ * Λp with hκ
  have hκv : κ (lam s₀) = lam s₀ := by rw [hκ, GTilde.coe_mul_apply, ← hv, GTilde.inv_apply_apply]
  have hκl : lor κ = G⁻¹ * (Gm⁻¹ * Gp) * G := by
    rw [hκ, ConeRecutCircle.lor_mul, ConeRecutCircle.lor_inv, hm1, hp1]; group
  have hσ : G⁻¹ • e (c s₀) ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff _).2 hd
  have key := label_le_of_past hε hσ (w := w) (v := lam s₀) (by rw [isoField_smul hε _ hd, hG.self_of_nhds.1, inv_smul_smul])
    (by rw [isoField_smul hε' _ hd, hG.self_of_nhds.2, inv_smul_smul]) (hI s₀) hκv (fun τ hτ hτσ => by
      have hτd := isoLeaf_subset_deSitter hε' hσ hτ
      have h3 : G • τ ∈ isoLeaf (-ε) (e (c s₀)) := by
        refine (mem_isoLeaf_iff' hε' hd).2 ⟨(HS.smul_mem_piece_iff _).2 hτd, ?_⟩
        rw [isoField_smul hε' _ hτd, ((mem_isoLeaf_iff' hε' hσ).1 hτ).2, isoField_smul hε' _ hd, smul_inv_smul]
      have h4 := hsp.2.1 _ h3 (by rwa [← dsLe_smul_iff G⁻¹, inv_smul_smul])
      rw [hκl, ← dsLe_smul_iff G, ← dsLe_smul_iff Gm]
      simpa only [mul_smul, smul_inv_smul] using h4) hx hx'
  -- `Λp = Λm κ`
  have hfin : Λp x = Λm (κ x) := by rw [hκ, GTilde.coe_mul_apply, GTilde.apply_inv_apply]
  rw [hfin]
  have hmm := GTilde.strictMono Λm
  rcases eq_one_or_neg_one hε with rfl | rfl
  · simp only [one_mul] at key ⊢; exact hmm.monotone key
  · simp only [neg_one_mul, neg_le_neg_iff] at key ⊢; exact hmm.monotone key

/-! ## 6. The hypotheses, and the leaf over `a` -/

/-- **The hypotheses of the target**: `Σ = M` compact, `A` a singular HS-surface no photon of which has degree `≥ 4`; `T` a de Sitter region that contains no closed causal curve and, for `ε = ±1`, no closed `ε`-leaf continued through `S₂`; every singular point of `T` is in `S₂` and positive in the convention of record; no
photon of `frontier T` is isolated; `Z` is a component of the non-isolated photons, homeomorphic to the circle, with a point of sign `b` in `closure T`. -/
structure Hyps (A : SingularHSStructure M) (T Z : Set M) (b : Bool) : Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  region : T ∈ A.dsRegions
  no_ccc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T
  no_closed : ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T
  sing : ∀ x ∈ T ∩ A.sing, x ∈ sTwo A
  pos : ∀ x ∈ T ∩ A.sing, A.IsPositiveGlueAt x
  isolated : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z
  component : Z ∈ nonisolatedComponents A.photonPart
  meets : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty
  circle : IsCircle Z

/-- They contain the hypotheses of `GX.ExtLeafProduct`. -/
theorem Hyps.product {b : Bool} (h : Hyps A T Z b) : ExtLeafProduct.Hypotheses A T Z b :=
  ⟨h.compact, h.surface, h.degrees, h.region, h.no_ccc, h.no_closed, fun x hx => Or.inr (h.sing x hx), h.component, h.meets⟩

/-- They contain those of `GX.SideLocal`, for one hyperbolic region `H`. -/
theorem Hyps.exists_side {b : Bool} (h : Hyps A T Z b) : ∃ H, SideLocal.Hyps A T H Z b :=
  SideLocal.Hyps.of_adjacent h.surface h.degrees h.region h.component h.circle h.meets

/-- The data near `Z`, future form. -/
theorem Hyps.near (h : Hyps A T Z true) : NearSide A T Z := by
  obtain ⟨H, hH⟩ := h.exists_side
  exact hH.nearSide

/-- **The leaf over `a`.** If `E a` is the end of the extended future `ε`-half-leaf of no point of `T ∩ S₂`, the `ε`-leaf of `T` that ends at `E a` is a whole leaf of the regular part, run by `c`; the extended `(−ε)`-half-leaf of `c s` ends at `E (β s)`, `β` continuous, `β → a`, and it meets no point of `S₂` for `s` large. -/
theorem Hyps.exists_leaf (h : Hyps A T Z true) (hε : ε ^ 2 = 1) (hE : IsPeriodicCover E) {a : ℝ}
    (ha : ∀ x ∈ T ∩ sTwo A, ¬ ExtFutureEnd A ε x (E a)) :
    ∃ c β, WholeLeaf A T ε c (E a) ∧ Continuous β ∧ (∀ s, ExtFutureEnd A (-ε) (c s) (E (β s))) ∧
      (∀ᶠ s in atTop, FutureEnd A (-ε) (c s) (E (β s))) ∧ Tendsto β atTop (𝓝 a) := by
  haveI := h.compact
  have hA := h.surface
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  have hε' := neg_sq_eq_one hε
  have hnear := h.near
  have hT := h.region
  have hEo : IsOpenMap E := hE.isCoveringMap.isLocalHomeomorph.isOpenMap
  have hbox := sTwo_box (A := A) hε
  have hbox' := sTwo_box (A := A) hε'
  have hUe := ExtLeafProduct.deBTZ_eq hA hT h.product.sing
  have hUT : ∀ {q}, q ∈ ExtLeafProduct.deBTZ A T → q ∈ T := fun hq => hq.1
  obtain ⟨Ψ, h1, h2⟩ := (h.product.over hε).product
  obtain ⟨Φ, h3, -⟩ := (h.product.over hε').product
  have hzd : ∀ η : ℝ, η ^ 2 = 1 → ∀ z : Z, (z : M) ∉ A.regDeSitter := fun η hη z =>
    LeafSink.notMem_regDeSitter_of_sink (hnear.sink η hη z z.2)
  set c₀ : ℝ → ExtLeafProduct.deBTZ A T := fun s => Ψ.symm (E a, s) with hc₀
  have hc₀c : Continuous c₀ := Ψ.symm.continuous.comp (by fun_prop)
  have hΨ : ∀ s, Ψ (c₀ s) = (E a, s) := fun s => Ψ.apply_symm_apply _
  have hfix : ∀ s, ExtFutureEnd A ε (c₀ s) (E a) := fun s => by
    have : ExtFutureEnd A ε (c₀ s) (Ψ (c₀ s)).1 := h1 (c₀ s)
    rwa [hΨ] at this
  have hreg : ∀ s, (c₀ s : M) ∈ A.regDeSitter := fun s => by
    have h4 : (c₀ s : M) ∈ T ∩ (A.regDeSitter ∪ sTwo A) := hUe ▸ (c₀ s).2
    exact h4.2.resolve_right fun h5 => ha _ ⟨h4.1, h5⟩ (hfix s)
  -- an extended leaf from `c₀ s` meets no point of `S₂`
  have hno : ∀ s x, x ∈ sTwo A → ¬ ExtRel A ε (c₀ s) x := fun s x hx hr =>
    ha x ⟨(mem_region_iff hε hT hr).1 (hUT (c₀ s).2), hx⟩ ((extFutureEndOn_iff hε hbox hr).1 (hfix s))
  have hleaf : ∀ s q, q ∈ A.regDeSitter → ExtRel A ε (c₀ s) q → A.IsoFutLeafRel ε (c₀ s) q := fun s q hq hr =>
    (ExtRelOn.leaf_or hε (fun x hx => notReg_of_box hbox hx) hr (hreg s) hq).resolve_right fun ⟨x, hx, h4, _⟩ => hno s x hx h4
  have hrel : ∀ s s', A.IsoFutLeafRel ε (c₀ s) (c₀ s') ↔ s ≤ s' := fun s s' => by
    have h4 := h2 (c₀ s) (c₀ s')
    rw [hΨ, hΨ] at h4
    constructor
    · intro hr
      exact (h4.1 (.of_leaf hr)).2.2
    · intro hs
      exact hleaf s _ (hreg s') (h4.2 ⟨Or.inr fun hx => notReg_of_box hbox hx (hreg s), rfl, hs⟩)
  have hfixr : ∀ s, FutureEnd A ε (c₀ s) (E a) := fun s => by
    obtain ⟨-, q, hq, hr, hqE⟩ := hfix s
    exact LeafSink.futureEnd_of_rel hε (hzd ε hε _) (hleaf s q hq hr) hqE
  have honto : ∀ s w, A.IsoFutLeafRel ε (c₀ s) w ∨ A.IsoFutLeafRel ε w (c₀ s) → ∃ s', (c₀ s' : M) = w := by
    intro s w hw
    have hwT : w ∈ T := hw.elim (fun hw => future_subset hε hT (hUT (c₀ s).2) hw) fun hw => past_subset hε hT (hUT (c₀ s).2) hw
    have hwd : w ∈ A.regDeSitter := hw.elim (fun hw => (isoLeafRel_regDeSitter hε hw.isoLeafRel).2) fun hw => (isoLeafRel_regDeSitter hε hw.isoLeafRel).1
    have hwU : w ∈ ExtLeafProduct.deBTZ A T := by rw [hUe]; exact ⟨hwT, Or.inl hwd⟩
    have h5 : (Ψ ⟨w, hwU⟩).1 = E a := by
      rcases hw with hw | hw
      · have := ((h2 (c₀ s) ⟨w, hwU⟩).1 (.of_leaf hw)).2.1
        rw [hΨ] at this; exact this.symm
      · have := ((h2 ⟨w, hwU⟩ (c₀ s)).1 (.of_leaf hw)).2.1
        rw [hΨ] at this; exact this
    refine ⟨(Ψ ⟨w, hwU⟩).2, ?_⟩
    simp only [hc₀, ← h5, Prod.mk.eta, Homeomorph.symm_apply_apply]
  have hL : WholeLeaf A T ε (fun s => (c₀ s : M)) (E a) :=
    ⟨continuous_subtype_val.comp hc₀c, fun s => hUT (c₀ s).2, hreg, hfixr, hrel, honto⟩
  -- the moving end, lifted
  set m : C(ℝ, Z) := ⟨fun s => (Φ (c₀ s)).1, continuous_fst.comp (Φ.continuous.comp hc₀c)⟩ with hm
  have hmE : ∀ s, ExtFutureEnd A (-ε) (c₀ s) (m s) := fun s => h3 (c₀ s)
  have hES : (E a : M) ∉ sTwo A := (hfix 0).1
  have hmoving : ∀ N ∈ 𝓝 a, ∀ᶠ s in atTop, FutureEnd A (-ε) (c₀ s) (m s) ∧ ∃ a' ∈ N, E a' = m s := fun N hN => by
    obtain ⟨V, hV, hVN⟩ := (mem_nhds_subtype _ _ _).1 (hEo.image_mem_nhds hN)
    filter_upwards [hL.tendsto_end.eventually (hnear.sink (-ε) hε' (E a) (E a).2 _
      (inter_mem hV ((finite_sTwo hA).isClosed.isOpen_compl.mem_nhds hES)))] with s hs
    obtain ⟨z', ⟨hz'V, hz'S⟩, -, hz', -⟩ := hs (hreg s)
    have h4 : z' = m s := ExtFutureEndOn.unique hε' hbox' (hmE s)
      ⟨hz'S, _, hreg s, .of_leaf (isoFutLeafRel_refl (hreg s)), hz'⟩
    rw [h4] at hz' hz'V
    obtain ⟨a', ha', h5⟩ := hVN (show m s ∈ _ from hz'V)
    exact ⟨hz', a', ha', h5⟩
  have hN₀ : Ioo (a - 1 / 2) (a + 1 / 2) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (hmoving _ hN₀)
  obtain ⟨-, a₀, ha₀, hEa₀⟩ := hs₀ s₀ le_rfl
  obtain ⟨β, ⟨hβ0, hβ⟩, -⟩ := hE.isCoveringMap.existsUnique_continuousMap_lifts m s₀ a₀ hEa₀
  have hβ' : ∀ s, E (β s) = m s := fun s => congrFun hβ s
  have hstay : ∀ s, s₀ ≤ s → β s ∈ Ioo (a - 1 / 2) (a + 1 / 2) := by
    have hno : ∀ s, s₀ ≤ s → β s ≠ a - 1 / 2 ∧ β s ≠ a + 1 / 2 := fun s hs => by
      obtain ⟨-, a', ha', h⟩ := hs₀ s hs
      obtain ⟨n, hn⟩ := hE.fiber _ _ (h.trans (hβ' s).symm)
      constructor <;> intro h' <;> rw [h'] at hn
      · have h4 : (-1 : ℝ) < n := by linarith [ha'.1, ha'.2]
        have h5 : (n : ℝ) < 0 := by linarith [ha'.1, ha'.2]
        have h4' : (-1 : ℤ) < n := by exact_mod_cast h4
        have h5' : n < (0 : ℤ) := by exact_mod_cast h5
        omega
      · have h4 : (0 : ℝ) < n := by linarith [ha'.1, ha'.2]
        have h5 : (n : ℝ) < 1 := by linarith [ha'.1, ha'.2]
        have h4' : (0 : ℤ) < n := by exact_mod_cast h4
        have h5' : n < (1 : ℤ) := by exact_mod_cast h5
        omega
    intro s hs
    have hc : ContinuousOn β (Icc s₀ s) := β.continuous.continuousOn
    constructor
    · by_contra hle
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hs hc
        (show a - 1 / 2 ∈ Icc (β s) (β s₀) from ⟨not_lt.1 hle, by rw [hβ0]; exact ha₀.1.le⟩)
      exact (hno t ht.1).1 h
    · by_contra hle
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc hs hc
        (show a + 1 / 2 ∈ Icc (β s₀) (β s) from ⟨by rw [hβ0]; exact ha₀.2.le, not_lt.1 hle⟩)
      exact (hno t ht.1).2 h
  refine ⟨fun s => c₀ s, β, hL, β.continuous, fun s => by rw [hβ' s]; exact hmE s, ?_, fun N hN => ?_⟩
  · filter_upwards [hmoving _ hN₀] with s hs
    rw [hβ' s]; exact hs.1
  · show ∀ᶠ s in atTop, β s ∈ N
    filter_upwards [hmoving _ (inter_mem hN hN₀), eventually_ge_atTop s₀] with s ⟨_, a', ha', h⟩ hs
    obtain ⟨n, hn⟩ := hE.fiber _ _ (h.trans (hβ' s).symm)
    have h4 := hstay s hs
    have h5 := ha'.2
    have : n = 0 := int_eq_zero_of_abs (abs_lt.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩)
    rw [this, Int.cast_zero, add_zero] at hn
    show β s ∈ N
    rw [hn]; exact ha'.1

/-- **The past end** of a whole regular leaf before which there is no point of `S₂`: a photon of `∂ℍ²₋(Σ)`, regular or not, near which the antipodal structure has a development of the de Sitter side. This uses that `frontier T` has no isolated photon. -/
theorem Hyps.exists_past (h : Hyps A T Z true) (hε : ε ^ 2 = 1) {z : M} (hc : WholeLeaf A T ε c z)
    (hno : ∀ s, ∀ x ∈ sTwo A, ¬ ExtRel A ε x (c s)) :
    ∃ z', PastEnd A ε (c 0) z' ∧ z' ∈ PhotonSides.bdPart A.neg true ∧ ∃ V ∈ 𝓝 z', ∃ dev, IsSideDev A.neg V dev := by
  haveI := h.compact
  have hA := h.surface
  haveI := hA.1.t2Space
  obtain ⟨-, z', hz', hE, -⟩ := LeafEndsGeneral.leaf_ends hA hε h.region h.no_ccc (h.no_closed ε hε) h.product.sing (hc.mem 0) (Or.inl (hc.reg 0))
  have hzS := IsEnd.notMem_sTwo hA h.region hz'
  obtain ⟨hzf, hzb⟩ : z' ∈ frontier T ∧ z' ∈ PhotonSides.bdPart A false := by
    rcases hz' with ⟨hzT, L, _, C, hC, -⟩ | hz'
    · exact absurd (h.sing z' ⟨hzT, hC.mem_sing⟩) hzS
    · exact hz'
  refine ⟨z', ?_, by rwa [bdPart_neg], DeSitterSideFullTurn.exists_dev hA.neg (T := T) (by rw [SingularHSStructure.dsRegions_neg]; exact h.region)
    (frontier_subset_closure hzf) (by rwa [bdPart_neg]) (by rw [photonPart_neg]; exact h.isolated z' hzf)⟩
  obtain ⟨-, q, hq, hr, hqE⟩ := hE
  have h1 : A.IsoFutLeafRel ε q (c 0) :=
    (ExtRelOn.leaf_or hε (fun x hx => notReg_of_box (sTwo_box hε) hx) hr hq (hc.reg 0)).resolve_right fun ⟨x, hx, _, h4⟩ => hno 0 x hx h4
  -- the past half-leaf can be started later
  rw [LeafSink.pastEnd_eq hε] at hqE ⊢
  refine LeafSink.futureEnd_of_rel (neg_sq_eq_one hε) ?_ ((isoFutLeafRel_antipodal_iff hε).2 h1) hqE
  rw [regDeSitter_antipodal]
  exact fun h' => ExtLeafProduct.photon_of_frontier hA h.region hzf (Or.inr (Or.inl h'))

/-! ## 7. The turn along one leaf, and the theorem in future form -/

/-- **The turn along one leaf**, tachyons in `T` allowed, future form. For `a` such that `E a` is the end of the extended future `ε`-half-leaf of no point of `T ∩ S₂`: the leaf `c` over `a`, the ends `E (β s)` of the extended `(−ε)`-half-leaves of its points, the label `lam` developed along `c`; `ε lam` increases strictly from its limit
`ε D a − 1` at `−∞`; `D ∘ β` jumps against `lam` as in `JumpAt` at every `s`; so `ε D (β s) ≤ ε lam s` for all `s`. -/
theorem Hyps.turn (h : Hyps A T Z true) (hε : ε ^ 2 = 1) (hE : IsPeriodicCover E) (hD : Continuous D)
    (hR : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds A T E D η) {a : ℝ} (ha : ∀ x ∈ T ∩ sTwo A, ¬ ExtFutureEnd A ε x (E a)) :
    ∃ c β lam, WholeLeaf A T ε c (E a) ∧ Continuous β ∧ (∀ s, ExtFutureEnd A (-ε) (c s) (E (β s))) ∧ Continuous lam ∧
      DevAlong A ε (D a) c lam ∧ StrictMono (fun s => ε * lam s) ∧ (∀ s, JumpAt ε (D a) lam (fun s => D (β s)) s) ∧
      Tendsto (fun s => ε * lam s) atBot (𝓝 (ε * D a - 1)) ∧ ∀ s, ε * D (β s) ≤ ε * lam s := by
  haveI := h.compact
  have hA := h.surface
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  obtain ⟨c, β, hc, hβc, hm, hm', hβ⟩ := h.exists_leaf hε hE ha
  obtain ⟨lam, hlc, hdev, s₁, hs₁⟩ := exists_devAlong h.near hε hE hD hR hc hβc hm' hβ
  have hz := LeafSink.notMem_regDeSitter_of_sink (h.near.sink ε hε (E a) (E a).2)
  have hmono := hdev.strictMono hε hlc hc hz
  have hbox := sTwo_box (A := A) hε
  obtain ⟨z', hz', hzb, V, hV, dev, hd⟩ := h.exists_past hε hc fun s x hx hr => by
    have h1 : ExtFutureEnd A ε (c s) (E a) :=
      ⟨fun hS => HyphypRegular.subset_photonPart_of_mem h.component (E a).2 (Or.inr (sTwo_subset_dsPart hS)), _, hc.reg s, .of_leaf (isoFutLeafRel_refl (hc.reg s)), hc.fixed s⟩
    exact ha x ⟨(mem_region_iff hε h.region hr).2 (hc.mem s), hx⟩ ((extFutureEndOn_iff hε hbox hr).2 h1)
  have htop : Tendsto lam atTop (𝓝 (D a)) :=
    ((hD.tendsto a).comp hβ).congr' (eventually_atTop.2 ⟨s₁, hs₁⟩)
  obtain ⟨hI, hbot⟩ := hdev.turn hε hlc hc hz htop hz' hzb hV hd
  have hJ := jumpAt h.near h.region hε hD (hR (-ε) (neg_sq_eq_one hε)) (fun x hx => h.pos x ⟨hx.1, sTwo_subset_sing hx.2⟩)
    (finite_sTwo hA) hc hβc hm hlc hdev hmono hI
  exact ⟨c, β, lam, hc, hβc, hm, hlc, hdev, hmono, hJ, hbot, le_of_jumps hlc hmono hs₁ hJ fun s => (hI s).1.le⟩

/-- **`D` is onto**, future form. The `a` of `Hyps.turn` are dense, the others being countable: `T ∩ S₂` is finite. -/
theorem Hyps.surjective_future (h : Hyps A T Z true) (hE : IsPeriodicCover E) (hD : Continuous D)
    (hR : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds A T E D η) : Function.Surjective D := by
  haveI := h.compact
  have hA := h.surface
  haveI := hA.1.t2Space
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ a, (∀ x ∈ T ∩ sTwo A, ¬ ExtFutureEnd A ε x (E a)) → ∃ a', ε * D a' < ε * D a - 1 / 2 := fun ε hε a ha => by
    obtain ⟨c, β, lam, -, -, -, -, -, -, -, hbot, hle⟩ := h.turn hε hE hD hR ha
    obtain ⟨s, hs⟩ := (hbot.eventually (gt_mem_nhds (show ε * D a - 1 < ε * D a - 1 / 2 by linarith))).exists
    exact ⟨β s, (hle s).trans_lt hs⟩
  -- the admissible parameters are dense
  have hdense : ∀ ε : ℝ, ε ^ 2 = 1 → Dense {a | ∀ x ∈ T ∩ sTwo A, ¬ ExtFutureEnd A ε x (E a)} := fun ε hε => by
    have hcount : {a | ∃ x ∈ T ∩ sTwo A, ExtFutureEnd A ε x (E a)}.Countable := by
      have h1 : {a | ∃ x ∈ T ∩ sTwo A, ExtFutureEnd A ε x (E a)} = ⋃ x ∈ T ∩ sTwo A, {a | ExtFutureEnd A ε x (E a)} := by
        ext a; simp
      rw [h1]
      refine (((finite_sTwo hA).subset inter_subset_right).countable).biUnion fun x hx => ?_
      rcases eq_empty_or_nonempty {a | ExtFutureEnd A ε x (E a)} with h2 | ⟨a₀, ha₀⟩
      · rw [h2]; exact countable_empty
      · refine (countable_range fun n : ℤ => a₀ + n).mono fun a ha => ?_
        obtain ⟨n, hn⟩ := hE.fiber a₀ a (Subtype.ext (ExtFutureEndOn.unique hε (sTwo_box hε) ha ha₀))
        exact ⟨n, hn.symm⟩
    have hsub : {a | ∃ x ∈ T ∩ sTwo A, ExtFutureEnd A ε x (E a)}ᶜ ⊆ {a | ∀ x ∈ T ∩ sTwo A, ¬ ExtFutureEnd A ε x (E a)} :=
      fun a ha x hx hx' => ha ⟨x, hx, hx'⟩
    exact (hcount.dense_compl ℝ).mono hsub
  have hun : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ x, ∃ a, ε * D a < x := fun ε hε x => by
    by_contra hcon
    push Not at hcon
    have hb : BddBelow (range fun a => ε * D a) := ⟨x, by rintro _ ⟨a, rfl⟩; exact hcon a⟩
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (range_nonempty fun a => ε * D a)
      (lt_add_of_pos_right _ (show (0 : ℝ) < 1 / 2 by norm_num))
    obtain ⟨a₁, ha₁, hadm⟩ := (hdense ε hε).inter_open_nonempty _
      ((isOpen_Iio (a := sInf (range fun a => ε * D a) + 1 / 2)).preimage (continuous_const.mul hD)) ⟨a, ha⟩
    obtain ⟨a', ha'⟩ := key ε hε a₁ hadm
    have := csInf_le hb ⟨a', rfl⟩
    have h2 : ε * D a₁ < sInf (range fun a => ε * D a) + 1 / 2 := ha₁
    simp only at this
    linarith
  intro x
  obtain ⟨u, hu⟩ := hun 1 (one_pow 2) x
  obtain ⟨v, hv⟩ := hun (-1) neg_one_sq (-x)
  exact mem_range_of_exists_le_of_exists_ge hD ⟨u, by linarith⟩ ⟨v, by linarith⟩

/-! ## 8. The antipodal structure, and the theorem -/

/-- **The negated circle of a circle positive of record is positive of record**, over a point of `dS²`, in degree `≥ 1`. (It has the same directions of `I⁺` in the angle and the same factor as the antipodal circle, `GX.GammaLinkCircle.IsPositiveGlue.antipode`.) -/
theorem isPositiveGlue_neg {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : 1 ≤ C.linkType.degree)
    (hC : C.IsPositiveGlue) : C.neg.IsPositiveGlue := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ hk
  obtain ⟨hf', hg'⟩ := GTilde.mirror_inv_degree hfg hg
  have hp' : -C.pt ∈ HS.piece 2 .deSitter := neg_mem_deSitter_iff'.2 hp
  have hθ' := isOrientedTangent_tangentNeg C.pt hθ
  have hn := h.neg
  have ha := h.antipode
  have h1 := (GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_forall_le (C := C.antipode) ha hp' hθ' hk hg' hf').1 hC.antipode
  rw [GammaLinkCircle.IsLiftedDev.iPlusTilde_eq (C := C.antipode) ha (GammaLinkCircle.IsLiftedDev.range_eq_univ (C := C.antipode) ha (by omega) hg' hf')] at h1
  refine (GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_forall_le (C := C.neg) hn hp' hθ' hk hg' hf').2 ?_
  rw [GammaLinkCircle.IsLiftedDev.iPlusTilde_eq (C := C.neg) hn (GammaLinkCircle.IsLiftedDev.range_eq_univ (C := C.neg) hn (by omega) hg' hf')]
  exact h1

/-- The antipodal structure has the same set `S₂`. -/
theorem sTwo_neg : sTwo A.neg = sTwo A := by
  ext x
  constructor
  · rintro ⟨L, _, C, hC, hp, hd⟩
    exact ⟨L, inferInstance, C.neg, hC.of_neg, neg_mem_deSitter_iff'.2 hp, by rw [C.linkType_degree_neg (by omega)]; exact hd⟩
  · rintro ⟨L, _, C, hC, hp, hd⟩
    exact ⟨L, inferInstance, C.neg, hC.neg, neg_mem_deSitter_iff'.2 hp, by rw [C.linkType_degree_neg (by omega)]; exact hd⟩

/-- A point of `S₂` positive of record for `A` is so for the antipodal structure. -/
theorem isPositiveGlueAt_neg {x : M} (hx : x ∈ sTwo A) (h : A.IsPositiveGlueAt x) : A.neg.IsPositiveGlueAt x := by
  obtain ⟨L, _, C, hC, hp, hd⟩ := hx
  obtain ⟨L', _, C', hC', h'⟩ := h
  exact ⟨L, inferInstance, C.neg, hC.neg, isPositiveGlue_neg hp (by omega) (hC'.isPositiveGlue hC h')⟩

/-- A closed extended `ε`-leaf of the antipodal structure is a closed extended `(−ε)`-leaf of `A`. -/
theorem hasClosedExtLeafIn_neg (hε : ε ^ 2 = 1) (h : HasClosedExtLeafIn A.neg ε T) : HasClosedExtLeafIn A (-ε) T := by
  obtain ⟨y, hy, hyd, x, hx, h1, h2⟩ := h
  have key : ∀ {u v : M}, ExtRel A.neg ε u v → ExtRel A (-ε) v u := fun {u v} h => by
    have h3 : ExtRelOn (antipodal A) (sTwo A.neg) (- -ε) u v := by rw [neg_neg]; exact h
    rw [extRelOn_antipodal_iff (neg_sq_eq_one hε), sTwo_neg] at h3
    exact h3
  exact ⟨y, hy, by rwa [SingularHSStructure.regDeSitter_neg] at hyd, x, by rwa [sTwo_neg] at hx, key h2, key h1⟩

/-- If `T` contains no closed causal curve of `A`, it contains none of the antipodal structure. -/
theorem no_ccc_neg (h : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) : ¬ ∃ γ : ℝ → M, A.neg.IsClosedCausalCurve γ ∧ range γ ⊆ T := by
  rintro ⟨γ, ⟨hγ, hp, s₁, s₂, hne⟩, hT⟩
  refine h ⟨γ ∘ Neg.neg, ⟨hγ.of_neg, fun s => ?_, -s₁, -s₂, by simpa using hne⟩, (range_comp_subset_range _ _).trans hT⟩
  show γ (-(s + 1)) = γ (-s)
  rw [show -(s + 1) = -s - 1 by ring]
  exact hp.sub_eq (-s)

/-- **The hypotheses for the structure of which `Z` is a circle of future photons.** -/
theorem Hyps.signed {b : Bool} (h : Hyps A T Z b) : Hyps (AnnulusFullTurn.signed A b) T Z true := by
  cases b
  · exact ⟨h.compact, h.surface.neg, hhd_neg h.degrees, by show T ∈ A.neg.dsRegions; rw [SingularHSStructure.dsRegions_neg]; exact h.region,
      no_ccc_neg h.no_ccc, fun ε hε hx => h.no_closed (-ε) (neg_sq_eq_one hε) (hasClosedExtLeafIn_neg hε hx),
      fun x hx => by show x ∈ sTwo A.neg; rw [sTwo_neg]; exact h.sing x hx, fun x hx => isPositiveGlueAt_neg (h.sing x hx) (h.pos x hx),
      fun z hz => by show ¬ IsIsolatedPt A.neg.photonPart z; rw [photonPart_neg]; exact h.isolated z hz,
      by show Z ∈ nonisolatedComponents A.neg.photonPart; rw [photonPart_neg]; exact h.component,
      by show (Z ∩ closure T ∩ PhotonSides.bdPart A.neg true).Nonempty; rw [bdPart_neg]; exact h.meets, h.circle⟩
  · exact h

open GX.DeSitterSide (IsSidePair)

/-- **`D` is onto for every pair**, from the structure of the hypotheses. -/
theorem Hyps.surjective {b : Bool} (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) : Function.Surjective D :=
  h.signed.surjective_future hP.cover hP.cont hP.reads

/-- **The theorem** (T-bbs-ds-turn-tachyon). `Σ` a compact singular HS-surface, no photon of degree `≥ 4`; `T` a de Sitter region that contains no closed causal curve and, for `ε = ±1`, no closed extended `ε`-leaf, every singular point of which is in `S₂` and positive in the convention of record; no isolated photon in `frontier T`; `Z` a
component of the non-isolated photons, homeomorphic to the circle, with a point of sign `b` in `closure T`. For **every** de Sitter-side pair `(E, D)` of `T`, `Z`, `b`, `D` is onto; and such a pair exists. -/
theorem turn_tachyon [CompactSpace M] {b : Bool} (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, x ∈ sTwo A ∧ A.IsPositiveGlueAt x) (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hcirc : IsCircle Z) (hm : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) :
    (∃ E D, IsSidePair A T Z b E D) ∧ ∀ E D, IsSidePair A T Z b E D → Function.Surjective D := by
  have h : Hyps A T Z b := ⟨inferInstance, hA, hhd, hT, hc, hx, fun x hx => (hs x hx).1, fun x hx => (hs x hx).2, hiso, hZ, hm, hcirc⟩
  obtain ⟨H, hH⟩ := h.exists_side
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hcirc
  obtain ⟨D, hP⟩ := hH.exists_isSidePair hE
  exact ⟨⟨E, D, hP⟩, fun E D hP => h.surjective hP⟩

end Leaf

/-! ## 9. The circles of photons of the suspension of a circle of degree `2` over a point of `dS²` -/

section Circle

open GX.LeafSink GX.ApexFlowBox GX.LeafExtended GX.LeafSinkLight GX.LeafEndsGeneral GX.ExtLeafProduct

local notation "𝕄" => Causal.Minkowski 2

/-- The null vector `(σ, cos u, sin u)`. -/
def nullVec (σ u : ℝ) : 𝕄 := mink3 σ (Real.cos u) (Real.sin u)

theorem continuous_nullVec (σ : ℝ) : Continuous (nullVec σ) := by
  unfold nullVec mink3; fun_prop

theorem nullVec_ne {σ : ℝ} (hσ : σ ^ 2 = 1) (u : ℝ) : nullVec σ u ≠ 0 := fun h => by
  have : σ = 0 := by have := congrArg Prod.fst h; simpa [nullVec] using this
  rw [this] at hσ; norm_num at hσ

theorem minkQ_nullVec {σ : ℝ} (hσ : σ ^ 2 = 1) (u : ℝ) : Causal.Flat.minkQ (nullVec σ u) = 0 := by
  rw [minkQ_coords]; simp only [nullVec, mink3_fst, mink3_snd_zero, mink3_snd_one]
  nlinarith [Real.sin_sq_add_cos_sq u]

/-- No positive combination of two null vectors of one sign is on a space-like line. -/
theorem tpMk_nullVec_add {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {σ : ℝ} (hσ : σ ^ 2 = 1) (u u' : ℝ) {c : ℝ}
    (hc : 0 ≤ c) : tpMk p (nullVec σ u + c • nullVec σ u') ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (tpMk_eq_zero_iff p).1 h
  have hq : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  have h1 := congrArg Causal.Flat.minkQ hk
  rw [Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, Causal.Flat.minkB_smul_right,
    minkQ_nullVec hσ, minkQ_nullVec hσ] at h1
  have h2 : Causal.Flat.minkB (nullVec σ u) (nullVec σ u') ≤ 0 := by
    rw [minkB_coords]; simp only [nullVec, mink3_fst, mink3_snd_zero, mink3_snd_one]
    have := Real.cos_le_one (u - u'); rw [Real.cos_sub] at this; nlinarith
  have h3 : k = 0 := by
    by_contra hne
    have := mul_pos (pow_pos (abs_pos.2 hne) 2) hq
    rw [sq_abs] at this; nlinarith [mul_nonneg hc (neg_nonneg.2 h2)]
  rw [h3, zero_smul] at hk
  have h4 := congrArg Prod.fst hk
  have h5 : σ * (1 + c) = 0 := by
    have : σ + c * σ = 0 := by simpa [nullVec] using h4
    linarith
  rcases mul_eq_zero.1 h5 with h5 | h5
  · rw [h5] at hσ; norm_num at hσ
  · linarith

theorem tpMk_nullVec {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {σ : ℝ} (hσ : σ ^ 2 = 1) (u : ℝ) :
    tpMk p (nullVec σ u) ≠ 0 := by
  have := tpMk_nullVec_add hp hσ u u le_rfl
  rwa [zero_smul, add_zero] at this

theorem dirOf_nullVec_ne_neg {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {σ : ℝ} (hσ : σ ^ 2 = 1) (u u' : ℝ) :
    dirOf p (nullVec σ u) ≠ -dirOf p (nullVec σ u') := by
  intro h
  have h0 := tpMk_nullVec hp hσ u'
  rw [← dirOf_neg p h0] at h
  obtain ⟨c, hc, h1⟩ := exists_pos_smul_of_dirOf_eq (tpMk_nullVec hp hσ u)
    (by rw [tpMk_neg']; exact neg_ne_zero.2 h0) h
  obtain ⟨k, hk⟩ := (tpMk_eq_tpMk_iff p).1 h1
  refine tpMk_nullVec_add hp hσ u u' hc.le ((tpMk_eq_zero_iff p).2 ⟨k, ?_⟩)
  rw [hk, smul_neg]; abel

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- In degree `≥ 2` one turn moves the lifted direction by more than `1`. -/
theorem exists_devHomeo_turn (Δ : C.DevData) (hk : 2 ≤ C.linkType.degree) :
    ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (H : ℝ ≃ₜ ℝ), (∀ s, linkCover C.pt θ (H s) = Δ.d s) ∧
      ∀ (s : ℝ) (n : ℤ), n ≠ 0 → 1 < |H (s + n) - H s| := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have turn : ∀ {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}, C.IsLiftedDev θ E D f →
      ∀ (s : ℝ) (n : ℤ), n ≠ 0 → 1 < |D (s + n) - D s| := by
    intro E D f h
    obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ (by omega)
    have h1 : ∀ s, D s + 1 < D (s + 1) := fun s => by
      rw [h.2.2.2.2, hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
      have h2 := GTilde.sub_one_lt_apply_of_fixed hg (D s)
      have h3 : (2 : ℝ) ≤ (C.linkType.degree : ℝ) := by exact_mod_cast hk
      linarith
    have hpos : ∀ (s : ℝ) (n : ℤ), 0 < n → 1 < D (s + n) - D s := fun s n hn => by
      have h2 : D (s + 1) ≤ D (s + n) := h.2.2.1.monotone (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      linarith [h1 s]
    intro s n hn
    rcases lt_or_gt_of_ne hn with h2 | h2
    · have := hpos (s + n) (-n) (by omega)
      rw [show s + (n : ℝ) + ((-n : ℤ) : ℝ) = s by push_cast; ring] at this
      rw [abs_sub_comm]; exact lt_of_lt_of_le this (le_abs_self _)
    · exact lt_of_lt_of_le (hpos s n h2) (le_abs_self _)
  rcases Δ.isLiftedDev_or hDc hD hf with h | h
  · obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ (by omega)
    have hr := h.range_eq_univ (by omega) hg hfg
    exact ⟨θ, (StrictMono.orderIsoOfSurjective D h.2.2.1 (range_eq_univ.1 hr)).toHomeomorph, hD, turn h⟩
  · obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ (by omega)
    have hr := h.range_eq_univ (by omega) hg hfg
    refine ⟨θ, (Homeomorph.neg ℝ).trans
      (StrictMono.orderIsoOfSurjective _ h.2.2.1 (range_eq_univ.1 hr)).toHomeomorph, fun s => ?_, fun s n hn => ?_⟩
    · show linkCover C.pt θ (D (- -s)) = _
      rw [neg_neg, hD]
    · have := turn h (-s) (-n) (neg_ne_zero.2 hn)
      show 1 < |D (- -(s + n)) - D (- -s)|
      simp only [Function.comp_apply] at this
      rwa [show -(-s + ((-n : ℤ) : ℝ)) = - -(s + n) by push_cast; ring] at this

/-- **A circle in the suspension** over the null vectors of one sign: `u ↦ [E (S u), U u]`, developed on the ray of `(σ, cos u, sin u)`,
is a function of `e^{iu}`, injective as such. -/
theorem exists_circle_map (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : C.linkType.degree = 2) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ S U : ℝ → ℝ, Continuous S ∧ Continuous U ∧ (∀ u, 0 < U u ∧ U u < Real.pi) ∧
      (∀ u, arcPt C.pt (Δ.vlift (S u)) (U u) = rayNormalize C.pt (nullVec σ u)) ∧
      ∀ u u', conePt Δ (S u) (U u) = conePt Δ (S u') (U u') ↔ Circle.exp u = Circle.exp u' := by
  obtain ⟨θ, H, hH, hturn⟩ := exists_devHomeo_turn Δ (by omega)
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective C.pt θ (dirOf C.pt (nullVec σ 0))
  obtain ⟨S, U, hS, hU, hU0, -, -, hSU⟩ := exists_cone_lift_vec Δ hH (continuous_nullVec σ) (tpMk_nullVec hp hσ)
    (fun u => dirOf_nullVec_ne_neg hp hσ u 0) C.pt (s₀ := H.symm t₀) (by rw [← hH, H.apply_symm_apply, ht₀])
  have hw := Δ.tpMk_vlift_ne
  have hSd : ∀ u, linkCover C.pt θ (H (S u)) = dirOf C.pt (nullVec σ u) := fun u => by
    rw [hH, ← Δ.dirOf_vlift, ← dirOf_arcPt C.pt (hw _) (hU0 u).1 (hU0 u).2, hSU,
      coe_rayNormalize _ (nullVec_ne hσ u), dirOf_smul_of_pos C.pt (tpMk_nullVec hp hσ u)
        (inv_pos.2 (norm_pos_iff.2 (nullVec_ne hσ u)))]
  have hbd : ∀ u u', |H (S u) - H (S u')| < 1 := fun u u' => by
    by_contra hcon
    push Not at hcon
    have hc : Continuous fun u => |H (S u) - H (S u')| := ((H.continuous.comp hS).sub continuous_const).abs
    obtain ⟨x, hx⟩ : (1 : ℝ) ∈ range fun u => |H (S u) - H (S u')| :=
      mem_range_of_exists_le_of_exists_ge hc ⟨u', by simp⟩ ⟨u, hcon⟩
    apply dirOf_nullVec_ne_neg hp hσ x u'
    rw [← hSd, ← hSd]
    rcases (abs_eq zero_le_one).1 hx with h1 | h1
    · rw [show H (S x) = H (S u') + 1 by linarith, linkCover_add_one]
    · rw [show H (S u') = H (S x) + 1 by linarith, linkCover_add_one, neg_neg]
  set F : ℝ → BiSusp L := fun u => conePt Δ (S u) (U u) with hF
  -- `F` is a function of `e^{iu}`, and injective as such
  have hFe : ∀ u u', F u = F u' ↔ Circle.exp u = Circle.exp u' := fun u u' => by
    constructor
    · intro h
      rw [hF] at h
      simp only [conePt] at h
      rw [BiSusp.mk_eq_mk] at h
      simp only [coe_proj (hU0 _).1 (hU0 _).2] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      swap; · exact absurd h1 (hU0 u).1.ne'
      swap; · exact absurd h1 (hU0 u).2.ne
      have h2' := congrArg Subtype.val h2
      simp only [coe_proj (hU0 _).1 (hU0 _).2] at h2'
      obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ h1
      have hn0 : n = 0 := by
        by_contra hne
        have := hturn (S u) n hne
        rw [← hn] at this
        exact absurd (hbd u' u) (not_lt.2 this.le)
      rw [hn0, Int.cast_zero, add_zero] at hn
      have h3 : rayNormalize C.pt (nullVec σ u) = rayNormalize C.pt (nullVec σ u') := by
        rw [← hSU, ← hSU, hn, h2']
      have h4 := congrArg (Subtype.val) h3
      rw [coe_rayNormalize _ (nullVec_ne hσ u), coe_rayNormalize _ (nullVec_ne hσ u')] at h4
      set α := ‖nullVec σ u‖⁻¹
      set β := ‖nullVec σ u'‖⁻¹
      have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
      have hα : α ≠ 0 := (inv_pos.2 (norm_pos_iff.2 (nullVec_ne hσ u))).ne'
      have h5 : α = β := by
        have := congrArg Prod.fst h4
        simp only [nullVec, Prod.smul_fst, mink3_fst, smul_eq_mul] at this
        exact mul_right_cancel₀ hσ0 this
      rw [← h5] at h4
      have h6 := smul_right_injective _ hα h4
      have h7 : Real.cos u = Real.cos u' := by
        have := congrArg (fun v : 𝕄 => v.2 0) h6; simpa [nullVec] using this
      have h8 : Real.sin u = Real.sin u' := by
        have := congrArg (fun v : 𝕄 => v.2 1) h6; simpa [nullVec] using this
      refine Subtype.ext ?_
      rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, h7, h8]
    · intro h
      have hv : nullVec σ u = nullVec σ u' := by
        have h1 := congrArg Subtype.val h
        rw [Circle.coe_exp, Circle.coe_exp] at h1
        have h2 := congrArg Complex.re h1
        have h3 := congrArg Complex.im h1
        rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h2
        rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at h3
        rw [nullVec, nullVec, h2, h3]
      have h1 := (hSd u).trans ((congrArg (dirOf C.pt) hv).trans (hSd u').symm)
      obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 h1
      have hn0 : n = 0 := by
        have h2 := hbd u' u
        rw [hn, add_sub_cancel_left, abs_lt] at h2
        have a1 : -1 < 2 * n := by exact_mod_cast h2.1
        have a2 : 2 * n < 1 := by exact_mod_cast h2.2
        omega
      rw [hn0, Int.cast_zero, mul_zero, add_zero] at hn
      have hSS : S u = S u' := (H.injective hn).symm
      have hUU : U u = U u' := by
        have e : ∀ x, U x = arcAngle C.pt (arcPt C.pt (Δ.vlift (S x)) (U x) : HS 2) (Δ.vlift (S x)) := fun x =>
          (arcAngle_arcPt C.pt (hw _) (hU0 x).1 (hU0 x).2).symm
        rw [e u, e u', hSU, hSU, hSS, hv]
      show conePt Δ (S u) (U u) = conePt Δ (S u') (U u')
      rw [hSS, hUU]
  exact ⟨S, U, hS, hU, hU0, hSU, hFe⟩

/-- Some null vector `v` of each sign has `B(p, v) ≥ 0`, `p` space-like. -/
theorem exists_nullVec_nonneg (hp : C.pt ∈ HS.piece 2 .deSitter) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∃ u, 0 ≤ Causal.Flat.minkB (C.pt : 𝕄) (nullVec σ u) := by
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  set z : ℂ := ⟨(C.pt : 𝕄).2 0, (C.pt : 𝕄).2 1⟩ with hz
  refine ⟨Complex.arg z, ?_⟩
  have h1 : z.re = _ := (Complex.norm_mul_cos_arg z).symm
  have h2 : z.im = _ := (Complex.norm_mul_sin_arg z).symm
  have h3 := Real.sin_sq_add_cos_sq (Complex.arg z)
  rw [minkB_coords]; simp only [nullVec, mink3_fst, mink3_snd_zero, mink3_snd_one]
  rw [minkQ_coords] at hq
  rw [show (C.pt : 𝕄).2 0 = z.re from rfl, show (C.pt : 𝕄).2 1 = z.im from rfl] at hq ⊢
  rw [h1, h2] at hq ⊢
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have h4 : ((C.pt : 𝕄).1 * σ) ^ 2 ≤ r ^ 2 := by rw [mul_pow, hσ]; nlinarith
  have h5 := abs_le_of_sq_le_sq h4 hr
  nlinarith [(abs_le.1 h5).2]

/-- The point of a meridian over a null vector `v` with `B(p, v) ≥ 0` is in the closure of the region of the apex. -/
theorem mem_closure_of_null (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {σ : ℝ} (hσ : σ ^ 2 = 1) {T : Set (BiSusp L)}
    (hT : T ∈ Δ.suspStructure.dsRegions) (hN : @BiSusp.north L C.nonempty ∈ T) {s r u₀ : ℝ} (h0 : 0 < r ∧ r < Real.pi)
    (hSU : arcPt C.pt (Δ.vlift s) r = rayNormalize C.pt (nullVec σ u₀))
    (hu₀ : 0 ≤ Causal.Flat.minkB (C.pt : 𝕄) (nullVec σ u₀)) : conePt Δ s r ∈ closure T := by
  haveI := C.nonempty
  have hπ := Real.pi_pos
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  obtain ⟨c, hc, hcv⟩ : ∃ c : ℝ, 0 < c ∧ arcVec C.pt (Δ.vlift s) r = c • nullVec σ u₀ := by
    have h1 := congrArg Subtype.val (hSU)
    have hne := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) r
    rw [arcPt, coe_rayNormalize _ hne, coe_rayNormalize _ (nullVec_ne hσ u₀)] at h1
    refine ⟨‖arcVec C.pt (Δ.vlift s) r‖ * ‖nullVec σ u₀‖⁻¹,
      mul_pos (norm_pos_iff.2 hne) (inv_pos.2 (norm_pos_iff.2 (nullVec_ne hσ u₀))), ?_⟩
    rw [mul_smul, ← h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]
  have hsU := Real.sin_pos_of_pos_of_lt_pi h0.1 h0.2
  have hds : ∀ t ∈ Ico 0 r, conePt Δ s t ∈ Δ.suspStructure.dsPart := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · have : conePt Δ s 0 = BiSusp.north L := BiSusp.eq_north_of_ht (by
        rw [conePt, BiSusp.ht_mk, projIcc_of_mem _ (⟨le_rfl, hπ.le⟩ : (0 : ℝ) ∈ Icc 0 Real.pi)])
      rw [this]; exact Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
    have htπ := ht.2.trans h0.2
    left
    rw [conePt, LeafSinkExtreme.mk_mem_regDeSitter_iff Δ _ (by rw [coe_proj ht0 htπ]; exact ht0)
      (by rw [coe_proj ht0 htπ]; exact htπ), coe_proj ht0 htπ]
    have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) t
    show 0 < Causal.Flat.minkQ ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄)
    rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkQ_smul]
    refine mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 hv)) 2) ?_
    have h1 : Real.sin r • arcVec C.pt (Δ.vlift s) t =
        Real.sin (r - t) • (C.pt : 𝕄) + (Real.sin t * c) • nullVec σ u₀ := by
      rw [mul_smul, ← hcv, arcVec, arcVec, Real.sin_sub]; module
    have h2 := congrArg Causal.Flat.minkQ h1
    rw [Causal.Flat.minkQ_smul, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul,
      minkQ_nullVec hσ, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right] at h2
    have h3 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht.2) (by linarith [h0.2])
    have h4 := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    have h5 : 0 < Real.sin r ^ 2 * Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) := by
      rw [h2]
      have := mul_pos (pow_pos h3 2) hq
      have := mul_nonneg h3.le (mul_nonneg (mul_pos h4 hc).le hu₀)
      linarith
    exact (mul_pos_iff_of_pos_left (pow_pos hsU 2)).1 h5
  have hc1 : Continuous fun t => conePt Δ s t := continuous_conePt Δ continuous_const continuous_id
  have hsub : (fun t => conePt Δ s t) '' Ico 0 r ⊆ T := by
    obtain ⟨x, hx, hTx⟩ := hT
    have e0 : conePt Δ s 0 = BiSusp.north L := BiSusp.eq_north_of_ht (by
      rw [conePt, BiSusp.ht_mk, projIcc_of_mem _ (⟨le_rfl, hπ.le⟩ : (0 : ℝ) ∈ Icc 0 Real.pi)])
    rw [hTx, connectedComponentIn_eq (hTx ▸ hN)]
    refine (isPreconnected_Ico.image _ hc1.continuousOn).subset_connectedComponentIn ⟨0, ⟨le_rfl, h0.1⟩, e0⟩ ?_
    rintro _ ⟨t, ht, rfl⟩; exact hds t ht
  refine closure_mono hsub (image_closure_subset_closure_image hc1 ⟨r, ?_, rfl⟩)
  rw [closure_Ico h0.1.ne]; exact ⟨h0.1.le, le_rfl⟩

/-- The point of a meridian developed on the ray of `(±1, cos u, sin u)` is read in `∂ℍ²±` in every chart. -/
theorem chart_mem_bdPiece (Δ : C.DevData) {b : Bool} {σ s r u : ℝ} (h0 : 0 < r ∧ r < Real.pi) (hσ : σ = cond b 1 (-1))
    (h : arcPt C.pt (Δ.vlift s) r = rayNormalize C.pt (nullVec σ u)) :
    ∀ e ∈ Δ.suspStructure.atlas, conePt Δ s r ∈ e.source → e (conePt Δ s r) ∈ HS.piece 2 (bdPiece b) := by
  intro e he hx
  have hσ2 : σ ^ 2 = 1 := by rw [hσ]; cases b <;> norm_num
  obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt (t := projIcc 0 Real.pi Real.pi_pos.le r) he (by rw [coe_proj h0.1 h0.2]; exact h0.1)
    (by rw [coe_proj h0.1 h0.2]; exact h0.2) hx
  rw [conePt, hg, HS.smul_mem_piece_iff, coe_proj h0.1 h0.2, h]
  have hk := inv_pos.2 (norm_pos_iff.2 (nullVec_ne hσ2 u))
  have h1 : Causal.Flat.minkQ ((rayNormalize C.pt (nullVec σ u) : HS 2) : 𝕄) = 0 := by
    rw [coe_rayNormalize _ (nullVec_ne hσ2 u), Causal.Flat.minkQ_smul, minkQ_nullVec hσ2, mul_zero]
  have h2 : ((rayNormalize C.pt (nullVec σ u) : HS 2) : 𝕄).1 = ‖nullVec σ u‖⁻¹ * σ := by
    rw [coe_rayNormalize _ (nullVec_ne hσ2 u)]; rfl
  cases b
  · exact ⟨h1, by rw [h2, hσ]; exact mul_neg_of_pos_of_neg (hσ ▸ hk) (by norm_num)⟩
  · exact ⟨h1, by rw [h2, hσ]; exact mul_pos (hσ ▸ hk) (by norm_num)⟩

/-- **The circle of photons of sign `b` beside the region of the apices**, for a circle over a point of `dS²` of degree `2`. -/
theorem exists_circle_of_hypotheses (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : C.linkType.degree = 2) {b : Bool}
    {T Z₀ : Set (BiSusp L)} (h' : ExtLeafProduct.Hypotheses Δ.suspStructure T Z₀ b) (hN : @BiSusp.north L C.nonempty ∈ T) :
    ∃ Z, ExtLeafProduct.Hypotheses Δ.suspStructure T Z b ∧ Nonempty (Z ≃ₜ Circle) := by
  haveI := C.nonempty
  haveI := C.t2Space_susp
  have hπ := Real.pi_pos
  set σ : ℝ := cond b 1 (-1) with hσdef
  have hσ : σ ^ 2 = 1 := by cases b <;> norm_num [hσdef]
  obtain ⟨S, U, hS, hU, hU0, hSU, hFe⟩ := exists_circle_map Δ hp hk hσ
  set F : ℝ → BiSusp L := fun u => conePt Δ (S u) (U u) with hF
  have hFc : Continuous F := continuous_conePt Δ hS hU
  set G : Circle → BiSusp L := fun z => F (Complex.arg z) with hG
  have hGe : ∀ u, G (Circle.exp u) = F u := fun u => (hFe _ _).2 (Circle.exp_arg _)
  have hGc : Continuous G := by
    have hqm : IsQuotientMap Circle.exp := Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
    exact hqm.continuous_iff.2 ((show G ∘ Circle.exp = F from funext hGe) ▸ hFc)
  have hGi : Function.Injective G := fun z z' h => by
    have := (hFe _ _).1 h
    rwa [Circle.exp_arg, Circle.exp_arg] at this
  have hZc : Nonempty (range G ≃ₜ Circle) := ⟨(hGc.isClosedEmbedding hGi).isEmbedding.toHomeomorph.symm⟩
  -- the points of the circle are photons of sign `b`
  have hFb : ∀ u, F u ∉ Δ.suspStructure.sing ∧ ∀ e ∈ Δ.suspStructure.atlas, F u ∈ e.source → e (F u) ∈ HS.piece 2 (bdPiece b) := fun u =>
    ⟨conePt_notMem_poles Δ (S u) (hU0 u).1 (hU0 u).2, chart_mem_bdPiece Δ (hU0 u) hσdef (hSU u)⟩
  have hZP : range G ⊆ Δ.suspStructure.photonPart := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨hns, h⟩ := hFb (Complex.arg z)
    refine (mem_photonPart_iff_of_notMem_sing hns).2 fun e he hx => ?_
    have := h e he hx
    cases b
    · exact Or.inr this
    · exact Or.inl this
  obtain ⟨u₀, hu₀⟩ := exists_nullVec_nonneg hp hσ
  have hcl : F u₀ ∈ closure T := mem_closure_of_null Δ hp hσ h'.region hN (hU0 u₀) (hSU u₀) hu₀
  have hzr : F u₀ ∈ range G := ⟨_, hGe u₀⟩
  have hb₀ : F u₀ ∈ PhotonSides.bdPart Δ.suspStructure b := by
    obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (hFb u₀).1
    exact Or.inl ⟨e, he, hx, (hFb u₀).2 e he hx⟩
  have hHy : ExtLeafProduct.Hypotheses Δ.suspStructure T (range G) b :=
    ⟨h'.compact, h'.surface, h'.degrees, h'.region, h'.no_ccc, h'.no_closed, h'.sing,
      (HypDegreeLightlike.photonCircle_eq_component h'.surface h'.degrees hZP hZc hzr).2, F u₀, ⟨hzr, hcl⟩, hb₀⟩
  exact ⟨range G, hHy, hZc⟩

end Circle

/-! ## 10. Instances -/

section Instances

open GX.LeafExtended
open GX.DeSitterSide (IsSidePair)

/-- **The suspension of a circle of degree `2` over a point of `dS²`, positive of record**: one region `T` contains both apices, which are in `S₂`, and for each sign `b` some `Z` has, with `T`, all the hypotheses; a pair exists and `D` is onto for every pair. -/
theorem instance_suspension {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hk : C.linkType.degree = 2) (hpos : C.IsPositiveGlue) :
    ∃ T, {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ⊆ T ∩ sTwo Δ.suspStructure ∧ ∀ b, ∃ Z, Hyps Δ.suspStructure T Z b ∧
      (∃ E D, IsSidePair Δ.suspStructure T Z b E D) ∧ ∀ E D, IsSidePair Δ.suspStructure T Z b E D → Function.Surjective D := by
  haveI := C.nonempty
  obtain ⟨T, hT, -, hZ⟩ := ExtLeafProduct.instance_susp Δ hp hk
  have hN := hT (Or.inl rfl)
  have hS := hT (Or.inr rfl)
  refine ⟨T, hT, fun b => ?_⟩
  obtain ⟨Z₀, h₀, -⟩ := hZ b
  obtain ⟨Z, h, hc⟩ := exists_circle_of_hypotheses Δ hp hk h₀ hN.1
  have hsing : ∀ x ∈ Δ.suspStructure.sing, x ∈ T ∩ sTwo Δ.suspStructure := fun x hx => by
    rcases hx with hx | hx
    · rw [BiSusp.eq_north_of_ht hx]; exact hN
    · rw [BiSusp.eq_south_of_ht hx]; exact hS
  have hH : Hyps Δ.suspStructure T Z b := by
    refine ⟨h.compact, h.surface, h.degrees, h.region, h.no_ccc, h.no_closed, fun x hx => (hsing x hx.2).2,
      fun x hx => Δ.isPositiveGlue_iff.2 hpos x hx.2, fun z hz hi => ?_, h.component, h.meets, hc⟩
    refine (Δ.suspStructure.hasRealLineChart_photonPart (fun hs => ?_) hi.mem).nonisolated hi
    have hzT : z ∉ T := by have := hz.2; rwa [(h.surface.isOpen_of_mem_dsRegions h.region).interior_eq] at this
    exact hzT (hsing z hs).1
  obtain ⟨H, hHs⟩ := hH.exists_side
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hc
  obtain ⟨D, hP⟩ := hHs.exists_isSidePair hE
  exact ⟨Z, hH, ⟨E, D, hP⟩, fun E D hP => hH.surjective hP⟩

/-- **The instance of the title**: a circle of type `.spacelike false 2`, positive of record. One region `T` of its suspension contains both apices, in `S₂`; the singular points of `T` have a link of non-trivial holonomy; for each sign `b` some `Z` has all the hypotheses, a pair exists and `D` is onto for every pair. -/
theorem instance_spacelike : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.spacelike false 2) ∧
    ∃ T, {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ⊆ T ∩ sTwo Δ.suspStructure ∧
      (∀ x ∈ T ∩ Δ.suspStructure.sing, CycleReturn.HasHolonomyAt Δ.suspStructure x) ∧ ∀ b, ∃ Z, Hyps Δ.suspStructure T Z b ∧
        (∃ E D, IsSidePair Δ.suspStructure T Z b E D) ∧ ∀ E D, IsSidePair Δ.suspStructure T Z b E D → Function.Surjective D := by
  obtain ⟨L, _, C, hpt, hC⟩ := (exists_hasType_listed.1 _ isoBasePt_mem).2 false 1 le_rfl
  replace hC : C.HasType (.spacelike false 2) := by simpa using hC
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  have hn : C.IsSpacelikeNegative := hC.isSpacelikeNegative
  have hne := TachyonPassage.linkType_ne_of_isSpacelikeNegative hn
  obtain ⟨T, hT, h⟩ := instance_suspension Δ hn.1 (by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl) hn.isPositiveGlue
  refine ⟨L, inferInstance, C, Δ, hC, T, hT, fun x hx => ?_, h⟩
  rcases hx.2 with hx | hx
  · rw [BiSusp.eq_north_of_ht hx]
    exact ⟨L, inferInstance, C, Δ.isApexLink_north, hne⟩
  · rw [BiSusp.eq_south_of_ht hx]
    refine ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, ?_⟩
    rw [GammaLinkCircle.linkType_antipode, GammaLinkCircle.hasType_iff.1 hC]
    decide

/-- **`HS²` with the point `[(0, 1, 0)]` of `dS²` declared singular**: `T = dS²`, `Z = ∂ℍ²_b`; the declared point is in `T ∩ S₂`, of trivial holonomy. All the hypotheses hold, a pair exists and `D` is onto for every pair. -/
theorem instance_hsPt (b : Bool) : Hyps hsPt (HS.piece 2 .deSitter) (HS.piece 2 (bdPiece b)) b ∧ isoBasePt ∈ HS.piece 2 .deSitter ∩ sTwo hsPt ∧
    (∃ E D, IsSidePair hsPt (HS.piece 2 .deSitter) (HS.piece 2 (bdPiece b)) b E D) ∧
      ∀ E D, IsSidePair hsPt (HS.piece 2 .deSitter) (HS.piece 2 (bdPiece b)) b E D → Function.Surjective D := by
  obtain ⟨h, hc, hx, -, -⟩ := ExtLeafProduct.instance_hsPt b
  have hsing : ∀ x ∈ hsPt.sing, x = isoBasePt := fun x hx => (hx : x ∈ (∅ ∪ {isoBasePt} : Set (HS 2))).resolve_left fun h => h
  have hpos : hsPt.IsPositiveGlueAt isoBasePt := by
    obtain ⟨p, -, hl, -⟩ := exists_isApexLink_declareAt (A := ofHSSurface (HS 2)) (x := isoBasePt) base_mem_reg
    exact ⟨_, inferInstance, _, hl, GammaLinkCircle.isPositiveGlue_regular p⟩
  have hH : Hyps hsPt (HS.piece 2 .deSitter) (HS.piece 2 (bdPiece b)) b := by
    refine ⟨h.compact, h.surface, h.degrees, h.region, h.no_ccc, h.no_closed, fun x hx' => by rw [hsing x hx'.2]; exact hx.2,
      fun x hx' => by rw [hsing x hx'.2]; exact hpos, fun z hz hi => ?_, h.component, h.meets, hc⟩
    refine (hsPt.hasRealLineChart_photonPart (fun hs => ?_) hi.mem).nonisolated hi
    have hzT : z ∉ HS.piece 2 .deSitter := by have := hz.2; rwa [(h.surface.isOpen_of_mem_dsRegions h.region).interior_eq] at this
    exact hzT (hsing z hs ▸ hx.1)
  obtain ⟨H, hHs⟩ := hH.exists_side
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hc
  obtain ⟨D, hP⟩ := hHs.exists_isSidePair hE
  exact ⟨hH, hx, ⟨E, D, hP⟩, fun E D hP => hH.surjective hP⟩

end Instances

end GX.TurnTachyon
