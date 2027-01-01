import GX.BBS.AdSBTZRay
import GX.BBS.HSCuspExtreme
import GX.BBS.LineProperTime
import GX.BBS.VertexGermSuspension
import GX.BBS.VertexOwnFutures
import GX.Lorentz.Cylindrical

/-!
# BBS § 7.2 at a BTZ-like line: a space-like slice passes through every point of it, and no cylindrical neighbourhood exists there

Target `T-bbs-s7-btzlike-no-cylinder` (`roadmap/roadmap.toml`, kind `research`; `papers/bbs/NOTES-3+1.md` N76 § 1); `l.` is a
line of `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms only. About `bbsrem:itemize_spacelike_slice_through`
(l.3031), its first sentence, and the second question of OQ-211. The author has answered CAUCHY and YES, particles only
(DEC-389), so this file is no example against the remark. No label is marked.

> A neighborhood $U$ of $p$ is said to be {\bf cylindrical} if $U$ is topologically a ball; $\partial_\pm C:=\partial U\cap
> I^\pm(p)$ is a spacelike disk; there are two disjoint closed spacelike slices $S_-, S_+$ homeomorphic to $S$ such that
> $S_-\subset I^-(S_+)$ and $I^\pm(p)\cap S_\pm= \partial_\pm C$. (l.3020–3027)
>
> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family of neighborhoods. (l.3035–3036)

## What is proved

If the singular lines of `M` may be BTZ-like, the sentence is false for a slice that is closed, edgeless, space-like and acausal: at
a point `p` of such a line one of `I⁺(p)`, `I⁻(p)` is empty (l.1048), so one of the caps `∂±C` is empty, and is not a disc.

* **No cylinder, every singular AdS structure**: `isCylindrical_false_of_btzLike`, at a point of a line of type `.btzFuture`,
  `.btzPast` or `.extremeBTZ b`, for every Causality `C` of record, every type `T` of the slices, every `U`. By `Iplus_eq_empty`,
  `Iminus_eq_empty`, in the relations of record, without `C`; `exists_extreme_line`: extreme lines with this property exist.
* `lower_slice_misses`: the slice `S₋` of a cylindrical neighbourhood, of any point of `M`, misses every future BTZ-like line,
  extreme or not, by `S₋ ⊂ I⁻(S₊)`. This is the step used in N76 § 1 against the corollary l.3042–3050.
* **The example**, both lines of `ℬ`, `b = true` for `c₊`, `b = false` for `c`, every `φ₁`, `ζ > 0`: `M = region φ₁ ζ b` is the part
  `|y₁| < η x₀` of `ℬ` (`η = −1` for `c₊`, `1` for `c`), the inside of the black hole, or of the white hole, with its singular line.
  **`slice_through_btzLike`**: `M` is a singular AdS spacetime homeomorphic to `ℂ × ℝ`, its singular set is one singular line, of class
  `{btzFuture}` or `{btzPast}`; through every point `p` of the line passes a space-like surface of record `S ≃ₜ ℂ`, acausal in `M`,
  that has no other point on the line; no `U` is a cylindrical neighbourhood of `p`.
* **`remarkForAllLines_false`**: the sentence for all singular AdS spacetimes `M ≃ₜ T × ℝ` and acausal slices `S ≃ₜ T` is false.
* `causality`: the relations of record of `M` form a Causality, `I^±_U(x)` is open also at the line. So « for every `C` » is not empty.
* **With « Cauchy surface » for « spacelike slice »** the example is not one: `cauchy_through_line`, if a Cauchy surface `S` of `M`
  passes through a point `y` of the line, `S ∖ {y}` is not connected, and `S` is not homeomorphic to `ℂ`.
* `instance_future`: `φ₁ = 0`, `ζ = 1`, the point `(−1, 0, 0, 0)` of `c₊`.

## The proof

`τ = √(t² − y₂²)`; off the line `M` is `|y₂| < t`, `|y₁| < η x₀` in `X₋₁`, modulo `γ₀` (`cls`). With `τ = tanh h`, `y₁/(η x₀) = tanh σ` the
metric is `(dσ² − dh²)/cosh² h + tanh² h dφ²`. `nA = (1 + τ)/(η x₀ − y₁) = e^{h + σ}` and `nB = (1 + τ)/(η x₀ + y₁) = e^{h − σ}` do not
increase along a causal curve run towards the line, and are both constant only if the curve is (`closer_of_isCurve`): for a pair of points it
is an inequality on the polar form (`closer_cls`); a curve that reaches the line stops there (`IsInward.eq_of_mem`), the line being space-like
(`line_const`). The slice is `nA nB³ = K` (`slice`), that is `σ = 2h + s`, `K = e^{−2s}`: `h + σ` and `h − σ` have positive weights,
so it is acausal; its first fundamental form is `3 dh²/cosh² h + tanh² h dφ²`. `regionHomeo`: `M ≃ₜ D² × ]−1, 1[` by
`(τ e^{2iπφ/ζ}, tanh σ)`, where the slice is a graph over `D²`. A Cauchy surface meets each inextensible curve `σ, φ = const.` once
(`inextensible_col`); the one that ends at `y` meets it at `y`; so off `y` it has points with `σ < σ(y)`, with `σ > σ(y)`, none with `σ(y)`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular spacetime homeomorphic to `S × ℝ` (l.3020) | ✓ in the example, `S = ℂ`; not used in `isCylindrical_false_of_btzLike` |
| « cylindrical » | ✓ the definition of record, `IsCylindrical`, DEC-213: `∂±C ≃ₜ ℂ` |
| a « spacelike slice through `p` » (l.3035) | ⚠ reading: a space-like surface of record, acausal in `M`: more than closed and space-like. The author means a Cauchy surface (DEC-389), for which this example says nothing: SCOPE (d) |
| the lines that `M` may have | all; the author means particles only (OQ-211, DEC-389) |

## SCOPE (disclosed)

* (a) A cap that is empty is not a disc: the definition of record and l.3024. If an empty cap were allowed, the sentence fails here too
  for small neighbourhoods, by hand, not formalized: for `U` of compact closure the other cap covers an annulus, so is not a disc.
* (b) The corollary l.3042–3050 is not refuted here: its `p` is on a particle, and `M` has none. `lower_slice_misses` is the half
  of the argument that does not depend on the example.
* (c) No extreme line is in the example, and no slice through one. `exists_extreme_line` has no Causality `C`. Light-like and space-like lines of degree `2`
  have a past and a future; nothing is said of them.
* (d) For a Cauchy surface `S ≃ₜ T` in place of the acausal slice the sentence is not decided here: `cauchy_through_line` says only that this `M`
  is no example against it. By hand, not formalized: there is one with an extreme BTZ-like line, which a compact Cauchy surface crosses (N76 § 1).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real Relation

namespace GX

open AcausalSlice (adsQuadricStructure)

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace BTZSlice

/-! ## 1. No cylindrical neighbourhood at a point without future, or without past -/

section General

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {x : M}

/-- A point with no future time-like curve in one neighbourhood has no chronological future. -/
theorem Iplus_eq_empty_of_futIn {U : Set M} (hU : U ∈ 𝓝 x)
    (h : A.FutIn (KLt (-1)) U x = ∅) : A.precausality.Iplus ⊤ {x} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨y, rfl, hz⟩
  rw [SingularChartStructure.precausality_lt_iff] at hz
  obtain ⟨w, ⟨γ, hγ, -, h0, -⟩, -⟩ := TransGen.head'_iff.1 hz
  obtain ⟨ε, hε, hεU⟩ := exists_parWin_mapsTo hγ.1 (s := 0) ⟨le_rfl, zero_le_one⟩ (h0 ▸ hU)
  have hb0 : 0 < min 1 (ε / 2) := lt_min one_pos (by linarith)
  have hb1 : min 1 (ε / 2) ≤ 1 := min_le_left _ _
  have hb2 : min 1 (ε / 2) ≤ ε / 2 := min_le_right _ _
  set b := min 1 (ε / 2)
  refine (eq_empty_iff_forall_notMem.1 h (γ b)) ⟨_, hγ.comp_affine le_rfl hb0 hb1,
    fun s hs => hεU _ ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, affine_mem_Icc le_rfl hb0 hb1 hs⟩,
    by simpa using h0, by simp⟩

/-- The same for the past. -/
theorem Iminus_eq_empty_of_pastIn {U : Set M} (hU : U ∈ 𝓝 x)
    (h : A.PastIn (KLt (-1)) U x = ∅) : A.precausality.Iminus ⊤ {x} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨y, rfl, hz⟩
  rw [SingularChartStructure.precausality_lt_iff] at hz
  obtain ⟨w, -, γ, hγ, -, -, h1⟩ := TransGen.tail'_iff.1 hz
  obtain ⟨ε, hε, hεU⟩ := exists_parWin_mapsTo hγ.1 (s := 1) ⟨zero_le_one, le_rfl⟩ (h1 ▸ hU)
  have ha0 : 0 ≤ max 0 (1 - ε / 2) := le_max_left _ _
  have ha1 : max 0 (1 - ε / 2) < 1 := max_lt one_pos (by linarith)
  have ha2 : 1 - ε / 2 ≤ max 0 (1 - ε / 2) := le_max_right _ _
  set a := max 0 (1 - ε / 2)
  refine (eq_empty_iff_forall_notMem.1 h (γ a)) ⟨_, hγ.comp_affine ha0 ha1 le_rfl,
    fun s hs => hεU _ ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, affine_mem_Icc ha0 ha1 le_rfl hs⟩,
    by simp, by simpa using h1⟩

/-- **« Points in a future BTZ-like singularity, extreme or not, have no future »** (l.1048), in every
singular AdS structure, for the chronological relation of the whole space. -/
theorem Iplus_eq_empty
    (hx : A.HasLineType x .btzFuture ∨ A.HasLineType x (.extremeBTZ true)) :
    A.precausality.Iplus ⊤ {x} = ∅ := by
  rcases hx with hx | hx
  all_goals
    obtain ⟨L, _, K, Δ, φ, hxφ, -, -, -, ε, hε, -, -, h⟩ := hx.bbsprop_classising
    obtain ⟨hO, hmem, -, -, hF, -⟩ := h ε hε le_rfl
  · exact Iplus_eq_empty_of_futIn (hO.mem_nhds hmem) (hF (Or.inl rfl)).1
  · exact Iplus_eq_empty_of_futIn (hO.mem_nhds hmem) (hF (Or.inr rfl)).1

/-- Points in a past BTZ-like singularity, extreme or not, have no past. -/
theorem Iminus_eq_empty
    (hx : A.HasLineType x .btzPast ∨ A.HasLineType x (.extremeBTZ false)) :
    A.precausality.Iminus ⊤ {x} = ∅ := by
  rcases hx with hx | hx
  all_goals
    obtain ⟨L, _, K, Δ, φ, hxφ, -, -, -, ε, hε, -, -, h⟩ := hx.bbsprop_classising
    obtain ⟨hO, hmem, -, -, -, hP, -⟩ := h ε hε le_rfl
  · exact Iminus_eq_empty_of_pastIn (hO.mem_nhds hmem) (hP (Or.inl rfl)).1
  · exact Iminus_eq_empty_of_pastIn (hO.mem_nhds hmem) (hP (Or.inr rfl)).1

/-- The line types of the BTZ-like lines, extreme or not. -/
def IsBTZLikeType (τ : LineType) : Prop :=
  τ = .btzFuture ∨ τ = .btzPast ∨ ∃ b, τ = .extremeBTZ b

/-- **A point of a BTZ-like line has no cylindrical neighbourhood**, whatever the space `T` to which the
slices `S₋`, `S₊` are homeomorphic: one of the caps `∂₊C`, `∂₋C` (l.3024) is empty, so not a disc. -/
theorem isCylindrical_false_of_btzLike {T : Type*} [TopologicalSpace T] (hC : C.toPrecausality = A.precausality)
    {τ : LineType} (hτ : IsBTZLikeType τ) (hx : A.HasLineType x τ) (U : Set M) :
    ¬ A.IsCylindrical C T x U := by
  rintro ⟨-, -, -, ⟨e⟩, ⟨e'⟩, -⟩
  have h : C.toPrecausality.Iplus ⊤ {x} = ∅ ∨ C.toPrecausality.Iminus ⊤ {x} = ∅ := by
    rw [hC]
    rcases hτ with rfl | rfl | ⟨_ | _, rfl⟩
    · exact Or.inl (Iplus_eq_empty (Or.inl hx))
    · exact Or.inr (Iminus_eq_empty (Or.inl hx))
    · exact Or.inr (Iminus_eq_empty (Or.inr hx))
    · exact Or.inl (Iplus_eq_empty (Or.inr hx))
  rcases h with h | h
  · exact eq_empty_iff_forall_notMem.1 h _ (e.symm 0).2.2
  · exact eq_empty_iff_forall_notMem.1 h _ (e'.symm 0).2.2

/-- **The lower slice of a cylindrical neighbourhood, of any point, misses the future BTZ-like lines**,
by `S₋ ⊂ I⁻(S₊)` (l.3026). -/
theorem lower_slice_misses {T : Type*} [TopologicalSpace T] (hC : C.toPrecausality = A.precausality)
    {p : M} {U : Set M} (h : A.IsCylindrical C T p U) :
    ∃ Sm Sp : Set M, A.IsSpacelikeSurface Sm ∧ A.IsSpacelikeSurface Sp ∧ Nonempty (Sm ≃ₜ T) ∧
      Nonempty (Sp ≃ₜ T) ∧ Sm ⊆ C.Iminus ⊤ Sp ∧
      ∀ q, A.HasLineType q .btzFuture ∨ A.HasLineType q (.extremeBTZ true) → q ∉ Sm := by
  obtain ⟨-, -, -, -, -, Sm, Sp, h1, h2, -, h3, h4, h5, -⟩ := h
  refine ⟨Sm, Sp, h1, h2, h3, h4, h5, fun q hq hqs => ?_⟩
  obtain ⟨s, -, hlt⟩ := h5 hqs
  have he : C.toPrecausality.Iplus ⊤ {q} = ∅ := by rw [hC]; exact Iplus_eq_empty hq
  exact eq_empty_iff_forall_notMem.1 he s ⟨q, rfl, hlt⟩

/-- **Extreme BTZ-like lines occur**: for each sign there is a local model `e(𝔢(L))` whose singular line is
extreme BTZ-like, future for `b = true`; its points have no future, or no past, in the relations of record. -/
theorem exists_extreme_line (b : Bool) : ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L)
    (Δ : K.DevData), ∀ s : ℝ, haveI : Nonempty L := K.nonempty
      (Δ.liftedSusp.kSuspStructure (-1)).HasLineType (singLine L s) (.extremeBTZ b) ∧
      (bif b then (Δ.liftedSusp.kSuspStructure (-1)).precausality.Iplus ⊤ {singLine L s}
        else (Δ.liftedSusp.kSuspStructure (-1)).precausality.Iminus ⊤ {singLine L s}) = ∅ := by
  obtain ⟨L, _, K, -, hK⟩ := exists_hasType_extremeBTZ (b := b)
    (HS.region_eq_of_mem (HS.base_mem (d := 2) (by norm_num) (bdPiece b)))
  obtain ⟨Δ⟩ := K.nonempty_devData
  haveI : Nonempty L := K.nonempty
  have h : ∀ s : ℝ, (Δ.liftedSusp.kSuspStructure (-1)).HasLineType (singLine L s) (.extremeBTZ b) := by
    intro s
    have := Δ.hasLineType_singLine (-1) s
    rwa [GammaLinkCircle.hasType_iff.1 hK] at this
  refine ⟨L, inferInstance, K, Δ, fun s => ⟨h s, ?_⟩⟩
  cases b
  · exact Iminus_eq_empty (Or.inr (h s))
  · exact Iplus_eq_empty (Or.inr (h s))

end General

/-! ## 2. The algebra of a pair of causally related points of the wedge -/

section Algebra

theorem ratio_le {r ρ Q Q' : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hQ : 0 < Q) (hQQ : Q < Q') (hQ' : Q' < 1)
    (h : (1 - Q') / r + (1 - Q) * r + Q' / ρ + Q * ρ ≤ 2) : r ≤ ρ := by
  by_contra hc
  rw [not_le] at hc
  have hrρ := mul_pos hr hρ
  have hd : 0 < r - ρ := by linarith
  have h2 : ((1 - Q') / r + (1 - Q) * r + Q' / ρ + Q * ρ) * (r * ρ) ≤ 2 * (r * ρ) :=
    mul_le_mul_of_nonneg_right h hrρ.le
  have e : ((1 - Q') / r + (1 - Q) * r + Q' / ρ + Q * ρ) * (r * ρ) =
      (1 - Q') * ρ + (1 - Q) * r * (r * ρ) + Q' * r + Q * ρ * (r * ρ) := by
    field_simp
  rw [e] at h2
  rcases le_or_gt (r * ρ * Q) Q' with hk | hk
  · have e1 : ρ * (r - 1) ^ 2 + (r - ρ) * (Q' - r * ρ * Q) ≤ 0 := by nlinarith
    have h3 : 0 ≤ (r - ρ) * (Q' - r * ρ * Q) := mul_nonneg hd.le (by linarith)
    have h4 : 0 ≤ ρ * (r - 1) ^ 2 := by positivity
    have h5 : ρ * (r - 1) ^ 2 = 0 := by linarith
    have h6 : (r - ρ) * (Q' - r * ρ * Q) = 0 := by linarith
    have h7 : r = 1 := by
      have := (mul_eq_zero.1 h5).resolve_left hρ.ne'
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this
      linarith
    have h8 := (mul_eq_zero.1 h6).resolve_left hd.ne'
    subst h7
    nlinarith
  · have e1 : r * (ρ - 1) ^ 2 + (r - ρ) * (r * ρ * (1 - Q) - (1 - Q')) ≤ 0 := by nlinarith
    have h1 : 1 < r * ρ := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have h3 : 0 < (r - ρ) * (r * ρ * (1 - Q) - (1 - Q')) := mul_pos hd (by nlinarith)
    have h4 : 0 ≤ r * (ρ - 1) ^ 2 := by positivity
    linarith

variable {m n p q m' n' p' q' : ℝ}

theorem mul_le_of_polar (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (hm' : 0 < m')
    (hn' : 0 < n') (hp' : 0 < p') (hq' : 0 < q') (h : m * n + p * q = 1) (h' : m' * n' + p' * q' = 1)
    (hP : m * n' + n * m' + p * q' + q * p' ≤ 2) (hQ : p * q < p' * q') : m' * p ≤ m * p' := by
  have key := ratio_le (r := m' / m) (ρ := p' / p) (Q := p * q) (Q' := p' * q') (div_pos hm' hm)
    (div_pos hp' hp) (mul_pos hp hq) hQ (by nlinarith [mul_pos hm' hn']) (by
      have e1 : (1 - p' * q') / (m' / m) = m * n' := by
        rw [show 1 - p' * q' = m' * n' by linarith]; field_simp
      have e2 : (1 - p * q) * (m' / m) = n * m' := by
        rw [show 1 - p * q = m * n by linarith]; field_simp
      have e3 : p' * q' / (p' / p) = p * q' := by field_simp
      have e4 : p * q * (p' / p) = q * p' := by field_simp
      rw [e1, e2, e3, e4]; exact hP)
  rw [div_le_div_iff₀ hm hp] at key
  linarith

/-- **The square `τ² = pq` does not increase towards the line.** -/
theorem tau_sq_le (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) (hm' : 0 < m')
    (hn' : 0 < n') (hp' : 0 < p') (hq' : 0 < q') (h : m * n + p * q = 1) (h' : m' * n' + p' * q' = 1)
    (hP : m * n' + n * m' + p * q' + q * p' ≤ 2)
    (hω : 0 ≤ (m' + n') * (p + q) - (m + n) * (p' + q')) : p' * q' ≤ p * q := by
  by_contra hc
  rw [not_le] at hc
  have a1 := mul_le_of_polar hm hn hp hq hm' hn' hp' hq' h h' hP hc
  have a2 := mul_le_of_polar hm hn hq hp hm' hn' hq' hp' (by linarith) (by linarith) (by linarith)
    (by linarith)
  have a3 := mul_le_of_polar hn hm hp hq hn' hm' hp' hq' (by linarith) (by linarith) (by linarith) hc
  have a4 := mul_le_of_polar hn hm hq hp hn' hm' hq' hp' (by linarith) (by linarith) (by linarith)
    (by linarith)
  have b1 : m' * p = m * p' := by nlinarith
  have b2 : m' * q = m * q' := by nlinarith
  have b3 : n' * p = n * p' := by nlinarith
  -- `m'² pq = m² p'q'` and `m'² mn = m² m'n'`
  have c1 : m' ^ 2 * (p * q) = m ^ 2 * (p' * q') := by
    calc m' ^ 2 * (p * q) = (m' * p) * (m' * q) := by ring
      _ = (m * p') * (m * q') := by rw [b1, b2]
      _ = _ := by ring
  have c2 : m' ^ 2 * (m * n) = m ^ 2 * (m' * n') := by
    have : m * n' = m' * n := by
      have : p * (m * n' - m' * n) = 0 := by linear_combination m * b3 - n * b1
      have := (mul_eq_zero.1 this).resolve_left hp.ne'
      linarith
    linear_combination (-m * m') * this
  have c3 : m' ^ 2 = m ^ 2 := by linear_combination c1 + c2 - m' ^ 2 * h + m ^ 2 * h'
  rw [c3] at c1
  have := mul_left_cancel₀ (pow_pos hm 2).ne' c1
  linarith

/-- With `T² = pq`: the null coordinate does not decrease. -/
theorem null_le {T T' : ℝ} (hT : 0 ≤ T) (hT1 : T < 1) (hn : 0 < n) (hn' : 0 < n') (h : m * n = 1 - T ^ 2)
    (h' : m' * n' = 1 - T' ^ 2) (hTT : T' ≤ T) (hP : m * n' + n * m' ≤ 2 * (1 - T * T')) :
    n * (1 + T') ≤ n' * (1 + T) := by
  by_contra hc
  rw [not_le] at hc
  have e : ((1 - T) * n' - (1 - T') * n) * ((1 + T) * n' - (1 + T') * n) =
      (m * n' + n * m' - 2 * (1 - T * T')) * (n * n') := by
    linear_combination (-n' ^ 2) * h - n ^ 2 * h'
  have h1 : 0 < (1 - T') * n - (1 - T) * n' := by nlinarith
  have h2 : 0 < ((1 - T) * n' - (1 - T') * n) * ((1 + T) * n' - (1 + T') * n) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [e] at h2
  nlinarith [mul_pos hn hn']

theorem null_lt {T T' : ℝ} (hT : 0 ≤ T) (hT1 : T < 1) (hn : 0 < n) (hn' : 0 < n') (h : m * n = 1 - T ^ 2)
    (h' : m' * n' = 1 - T' ^ 2) (hTT : T' ≤ T) (hP : m * n' + n * m' < 2 * (1 - T * T')) :
    n * (1 + T') < n' * (1 + T) := by
  refine lt_of_le_of_ne (null_le hT hT1 hn hn' h h' hTT hP.le) fun hc => ?_
  have e : ((1 - T) * n' - (1 - T') * n) * ((1 + T) * n' - (1 + T') * n) =
      (m * n' + n * m' - 2 * (1 - T * T')) * (n * n') := by
    linear_combination (-n' ^ 2) * h - n ^ 2 * h'
  rw [show (1 + T) * n' - (1 + T') * n = 0 by linarith, mul_zero] at e
  nlinarith [mul_pos hn hn']

/-- `pq′ + qp′ ≥ 2ττ′`. -/
theorem two_mul_le {T T' : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p')
    (hq' : 0 < q') (h : T ^ 2 = p * q) (h' : T' ^ 2 = p' * q') : 2 * (T * T') ≤ p * q' + q * p' := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [sq_nonneg (p * q' - q * p'), congrArg₂ (· * ·) h h']

/-- **Below the light cone of a point of the line**: `T` and `n′ m′ = 1`. -/
theorem polar_lt_one {T : ℝ} (hT : 0 ≤ T) (hn : 0 < n) (hm : 0 < m)
    (hn' : 0 < n') (h : m * n = 1 - T ^ 2) (h' : m' * n' = 1)
    (h1 : n < n' * (1 + T)) (h2 : m < m' * (1 + T)) : m * n' + n * m' < 2 := by
  have hT1 : T < 1 := by nlinarith [mul_pos hm hn]
  have h3 : n' * (1 - T) < n := by
    have a := mul_lt_mul_of_pos_right h2 (mul_pos hn hn')
    have b : m * (n * n') = (1 - T ^ 2) * n' := by rw [← mul_assoc, h]
    have c : m' * (1 + T) * (n * n') = (1 + T) * n := by linear_combination (1 + T) * n * h'
    rw [b, c] at a
    have : (1 + T) * (n' * (1 - T)) < (1 + T) * n := by nlinarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  have e : (m * n' + n * m' - 2) * (n * n') = (n - n' * (1 - T)) * (n - n' * (1 + T)) := by
    linear_combination n' ^ 2 * h + n ^ 2 * h'
  have : (n - n' * (1 - T)) * (n - n' * (1 + T)) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [← e] at this
  nlinarith [mul_pos hn hn']

/-- **Two causally related points with the same functions are equal.** -/
theorem eq_of_null {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (hp : 0 < p) (hq : 0 < q) (hp' : 0 < p')
    (hq' : 0 < q') (h : m * n = 1 - T ^ 2) (h' : m' * n' = 1 - T' ^ 2) (e : T ^ 2 = p * q)
    (e' : T' ^ 2 = p' * q') (h1 : (1 + T') * n = (1 + T) * n') (h2 : (1 + T') * m = (1 + T) * m')
    (hP : m * n' + n * m' + p * q' + q * p' ≤ 2) : m = m' ∧ n = n' ∧ p = p' ∧ q = q' := by
  have hTe : T' = T := by
    have a : (1 + T) * (1 + T') * ((1 - T) * (1 + T') - (1 - T') * (1 + T)) = 0 := by
      linear_combination (1 + T') * m * h1 + (1 + T) * n' * h2 - (1 + T') ^ 2 * h + (1 + T) ^ 2 * h'
    have b := (mul_eq_zero.1 a).resolve_left (by positivity)
    linarith
  subst hTe
  have n2 := mul_left_cancel₀ (show (1 + T') ≠ 0 by positivity) h1
  have m2 := mul_left_cancel₀ (show (1 + T') ≠ 0 by positivity) h2
  subst n2 m2
  have hPQ : p * q' + q * p' ≤ 2 * T' ^ 2 := by linarith
  have h4 : p * q' = q * p' := by
    have c : (p * q') * (q * p') = T' ^ 2 * T' ^ 2 := by
      calc (p * q') * (q * p') = (p * q) * (p' * q') := by ring
        _ = _ := by rw [← e, ← e']
    have d : 0 < p * q' + q * p' := add_pos (mul_pos hp hq') (mul_pos hq hp')
    have a : (p * q' - q * p') ^ 2 ≤ 0 := by nlinarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm a (sq_nonneg _))
    linarith
  have h5 : p = p' := by
    refine (pow_left_inj₀ hp.le hp'.le two_ne_zero).1 ?_
    have : q * (p ^ 2 - p' ^ 2) = 0 := by linear_combination p' * h4 - p * e + p * e'
    have := (mul_eq_zero.1 this).resolve_left hq.ne'
    linarith
  subst h5
  exact ⟨rfl, rfl, rfl, (mul_left_cancel₀ hp.ne' (by linarith)).symm⟩

end Algebra

/-! ## 3. Paths towards the line -/

section Path

theorem trans_of_local {R : ℝ → ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (ht : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, x ≤ y → y ≤ z → R x y → R y z → R x z)
    (h : ∀ s ∈ Icc a b, ∃ ε > 0, ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, |s₁ - s| < ε → |s₂ - s| < ε →
      s₁ ≤ s₂ → R s₁ s₂) : R a b := by
  set S := {s ∈ Icc a b | R a s} with hS
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have haS : a ∈ S := by
    obtain ⟨ε, hε, hw⟩ := h a haI
    exact ⟨haI, hw a haI a haI (by simpa) (by simpa) le_rfl⟩
  have hbdd : BddAbove S := ⟨b, fun s hs => hs.1.2⟩
  set c := sSup S
  have hac : a ≤ c := le_csSup hbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun s hs => hs.1.2
  obtain ⟨ε, hε, hw⟩ := h c ⟨hac, hcb⟩
  obtain ⟨s₁, hs₁, h1⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (show c - ε < c by linarith)
  have h1c := le_csSup hbdd hs₁
  set s₂ := min b (c + ε / 2)
  have h2 : c ≤ s₂ := le_min hcb (by linarith)
  have h2' : s₂ ≤ c + ε / 2 := min_le_right _ _
  have hs₂ : s₂ ∈ Icc a b := ⟨hac.trans h2, min_le_left _ _⟩
  have hR := hw s₁ hs₁.1 s₂ hs₂ (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith) (h1c.trans h2)
  have hS₂ : s₂ ∈ S := ⟨hs₂, ht a haI s₁ hs₁.1 s₂ hs₂ hs₁.1.1 (h1c.trans h2) hs₁.2 hR⟩
  have h3 := le_csSup hbdd hS₂
  rcases min_choice b (c + ε / 2) with e | e
  · rw [show s₂ = b from e] at hS₂; exact hS₂.2
  · have : s₂ = c + ε / 2 := e
    linarith

variable {N : Type*} [TopologicalSpace N] {A B T : N → ℝ} {l : Set N}

/-- `z′` is nearer the line than `z`. -/
def Closer {N : Type*} (A B T : N → ℝ) (z z' : N) : Prop :=
  A z' ≤ A z ∧ B z' ≤ B z ∧ T z' ≤ T z ∧ (A z' = A z → B z' = B z → z' = z)

omit [TopologicalSpace N] in
theorem Closer.refl (z : N) : Closer A B T z z := ⟨le_rfl, le_rfl, le_rfl, fun _ _ => rfl⟩

omit [TopologicalSpace N] in
theorem Closer.trans {x y z : N} (h : Closer A B T x y) (h' : Closer A B T y z) :
    Closer A B T x z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  refine ⟨k1.trans h1, k2.trans h2, k3.trans h3, fun e1 e2 => ?_⟩
  have a1 : A y = A x := by linarith
  have b1 : B y = B x := by linarith
  rw [k4 (by linarith) (by linarith), h4 a1 b1]

/-- **A path towards the line `l`** on `[0, 1]`: near each parameter off `l` it goes nearer, and it does
not move along `l`. -/
structure IsInward (A B T : N → ℝ) (l : Set N) (c : ℝ → N) : Prop where
  cont : ContinuousOn c (Icc 0 1)
  reg : ∀ s ∈ Icc (0 : ℝ) 1, c s ∉ l → ∃ ε > 0, ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
    |s₁ - s| < ε → |s₂ - s| < ε → s₁ ≤ s₂ → Closer A B T (c s₁) (c s₂)
  line : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ l → ∃ ε > 0, ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
    |s₁ - s| < ε → |s₂ - s| < ε → s₁ ≤ s₂ → c s₁ ∈ l → c s₂ ∈ l → c s₂ = c s₁

variable {c : ℝ → N}

theorem IsInward.closer_of_reg (h : IsInward A B T l c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hr : ∀ s ∈ Icc a b, c s ∉ l) : Closer A B T (c a) (c b) := by
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  refine trans_of_local (R := fun s t => Closer A B T (c s) (c t)) hab
    (fun _ _ _ _ _ _ _ _ h1 h2 => h1.trans h2) fun s hs => ?_
  obtain ⟨ε, hε, hw⟩ := h.reg s (hI hs) (hr s hs)
  exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ => hw s₁ (hI h₁) s₂ (hI h₂)⟩

variable (hA : Continuous A) (hB : Continuous B) (hT : Continuous T) (hl : IsClosed l)
  (hT0 : ∀ z ∈ l, T z = 0) (hTp : ∀ z ∉ l, 0 < T z)

include hT hl hT0 hTp in
/-- **On the line, the path stops.** -/
theorem IsInward.eq_of_mem (h : IsInward A B T l c) {u s : ℝ} (hu : 0 ≤ u) (hus : u ≤ s) (hs : s ≤ 1)
    (hul : c u ∈ l) : c s = c u := by
  have hI : ∀ {t}, u ≤ t → t ≤ s → t ∈ Icc (0 : ℝ) 1 := fun h1 h2 => ⟨hu.trans h1, h2.trans hs⟩
  have hall : ∀ t ∈ Icc u s, c t ∈ l := by
    intro t ht
    by_contra htl
    -- the last parameter on the line before `t`
    set Z := Icc u t ∩ c ⁻¹' l
    have hIt : Icc u t ⊆ Icc 0 1 := fun x hx => hI hx.1 (hx.2.trans ht.2)
    have hZc : IsClosed Z := (h.cont.mono hIt).preimage_isClosed_of_isClosed isClosed_Icc hl
    have huZ : u ∈ Z := ⟨⟨le_rfl, ht.1⟩, hul⟩
    have hbdd : BddAbove Z := ⟨t, fun x hx => hx.1.2⟩
    set w := sSup Z
    have hwZ : w ∈ Z := hZc.csSup_mem ⟨u, huZ⟩ hbdd
    have hwt : w < t := lt_of_le_of_ne hwZ.1.2 fun e => htl (e ▸ hwZ.2)
    have hle : ∀ x ∈ Ioc w t, T (c t) ≤ T (c x) := fun x hx =>
      (h.closer_of_reg (hu.trans (hwZ.1.1.trans hx.1.le)) hx.2 (ht.2.trans hs) fun y hy hyl =>
        absurd (le_csSup hbdd (show y ∈ Z from ⟨⟨hwZ.1.1.trans (hx.1.le.trans hy.1), hy.2⟩, hyl⟩))
          (not_le.2 (hx.1.trans_le hy.1))).2.2.1
    have hct : Tendsto (fun x => T (c x)) (𝓝[Ioc w t] w) (𝓝 (T (c w))) :=
      (hT.continuousAt.comp_continuousWithinAt (h.cont w (hIt hwZ.1))).mono
        fun x hx => hIt ⟨hwZ.1.1.trans hx.1.le, hx.2⟩
    haveI : (𝓝[Ioc w t] w).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hwt.ne]; exact ⟨le_rfl, hwt.le⟩
    have := ge_of_tendsto hct (eventually_mem_nhdsWithin.mono hle)
    rw [hT0 _ hwZ.2] at this
    exact absurd (hTp _ htl) (not_lt.2 this)
  refine trans_of_local (R := fun x y => c y = c x) hus (fun _ _ _ _ _ _ _ _ h1 h2 => h2.trans h1)
    fun t ht => ?_
  obtain ⟨ε, hε, hw⟩ := h.line t (hI ht.1 ht.2) (hall t ht)
  exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ k1 k2 k3 => hw s₁ (hI h₁.1 h₁.2) s₂ (hI h₂.1 h₂.2) k1 k2 k3
    (hall _ h₁) (hall _ h₂)⟩

include hA hB hT hl hT0 hTp in
/-- **An inward path goes nearer and nearer the line**, the line included. -/
theorem IsInward.closer [T2Space N] (h : IsInward A B T l c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : Closer A B T (c a) (c b) := by
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  by_cases hr : ∀ s ∈ Icc a b, c s ∉ l
  · exact h.closer_of_reg ha hab hb hr
  push Not at hr
  obtain ⟨t, ht, htl⟩ := hr
  set Z := Icc a b ∩ c ⁻¹' l
  have hZc : IsClosed Z := (h.cont.mono hI).preimage_isClosed_of_isClosed isClosed_Icc hl
  have hbdd : BddBelow Z := ⟨a, fun x hx => hx.1.1⟩
  set v := sInf Z
  have hvZ : v ∈ Z := hZc.csInf_mem ⟨t, ht, htl⟩ hbdd
  rw [h.eq_of_mem hT hl hT0 hTp (ha.trans hvZ.1.1) hvZ.1.2 hb hvZ.2]
  rcases hvZ.1.1.eq_or_lt with e | hav
  · rw [← e]; exact Closer.refl _
  have hreg : ∀ x ∈ Ico a v, ∀ s ∈ Icc a x, c s ∉ l := fun x hx s hs hsl =>
    absurd (csInf_le hbdd (show s ∈ Z from ⟨⟨hs.1, hs.2.trans (hx.2.le.trans hvZ.1.2)⟩, hsl⟩))
      (not_le.2 (hs.2.trans_lt hx.2))
  have hle : ∀ x ∈ Ico a v, Closer A B T (c a) (c x) := fun x hx =>
    h.closer_of_reg ha hx.1 (hx.2.le.trans (hvZ.1.2.trans hb)) (hreg x hx)
  have hle' : ∀ x ∈ Ico a v, ∀ y ∈ Ico x v, Closer A B T (c x) (c y) := fun x hx y hy =>
    h.closer_of_reg (ha.trans hx.1) hy.1 (hy.2.le.trans (hvZ.1.2.trans hb))
      fun s hs => hreg y ⟨hx.1.trans hy.1, hy.2⟩ s ⟨hx.1.trans hs.1, hs.2⟩
  have hc : ∀ x ∈ Ico a v, Tendsto c (𝓝[Ico x v] v) (𝓝 (c v)) := fun x hx =>
    (h.cont v (hI hvZ.1)).mono fun y hy => hI ⟨hx.1.trans hy.1, hy.2.le.trans hvZ.1.2⟩
  have hne : ∀ x ∈ Ico a v, (𝓝[Ico x v] v).NeBot := fun x hx => by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hx.2.ne]; exact ⟨hx.2.le, le_rfl⟩
  have hav' : a ∈ Ico a v := ⟨le_rfl, hav⟩
  have hlim : ∀ {F : N → ℝ}, Continuous F → (∀ x ∈ Ico a v, ∀ y ∈ Ico x v, F (c y) ≤ F (c x)) →
      ∀ x ∈ Ico a v, F (c v) ≤ F (c x) := fun {F} hF hm x hx => by
    haveI := hne x hx
    exact le_of_tendsto ((hF.tendsto _).comp (hc x hx)) (eventually_mem_nhdsWithin.mono (hm x hx))
  have lA := hlim hA fun x hx y hy => (hle' x hx y hy).1
  have lB := hlim hB fun x hx y hy => (hle' x hx y hy).2.1
  have lT := hlim hT fun x hx y hy => (hle' x hx y hy).2.2.1
  refine ⟨lA a hav', lB a hav', lT a hav', fun e1 e2 => ?_⟩
  haveI := hne a hav'
  refine tendsto_nhds_unique (hc a hav') (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨k1, k2, -, k4⟩ := hle x hx
  exact (k4 (le_antisymm k1 (e1 ▸ lA x hx)) (le_antisymm k2 (e2 ▸ lB x hx))).symm

end Path

/-! ## 4. The region of `ℬ` between a line and the horizon -/

/-- `x` before `y` for `R` when the line is in the future (`b = true`), after it when it is in the past. -/
def Tow {X : Type*} (b : Bool) (R : X → X → Prop) (x y : X) : Prop := bif b then R x y else R y x

section Region

variable (φ₁ ζ : ℝ) (b : Bool)

/-- **The region `M_b` of `ℬ`**, `|y₁| < η x₀`: it contains one of the two lines, `c₊` for `b = true`
(`η = −1`), `c` for `b = false` (`η = 1`), and is bounded by the horizon `x₀² = y₁²`. -/
def region : Opens (AdSBTZSpace φ₁ ζ) := adsBTZRayOpens φ₁ ζ (adsBTZSign b) 1 1

/-- The line in the region. -/
def lineIn : Set (region φ₁ ζ b) := Subtype.val ⁻¹' adsBTZLine φ₁ ζ (adsBTZSign b)

variable {φ₁ ζ b}

/-- `η x₀`. -/
def xc (z : region φ₁ ζ b) : ℝ := adsBTZSign b * AdSBTZSpace.x₀ φ₁ ζ z

/-- `y₁`. -/
def yc (z : region φ₁ ζ b) : ℝ := AdSBTZSpace.y₁ φ₁ ζ z

/-- `τ = √(t² − y₂²)`; `arcsin τ` is the length of the time-like geodesic to the line, orthogonal to it. -/
def tc (z : region φ₁ ζ b) : ℝ := √(1 - xc z ^ 2 + yc z ^ 2)

/-- `(1 + τ)/(η x₀ − y₁)`. -/
def nA (z : region φ₁ ζ b) : ℝ := (1 + tc z) / (xc z - yc z)

/-- `(1 + τ)/(η x₀ + y₁)`. -/
def nB (z : region φ₁ ζ b) : ℝ := (1 + tc z) / (xc z + yc z)

theorem region_pos (z : region φ₁ ζ b) : 0 < xc z - yc z ∧ 0 < xc z + yc z := by
  have h : |yc z| < xc z := z.2.1
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor <;> linarith

theorem continuous_xc : Continuous (xc : region φ₁ ζ b → ℝ) :=
  continuous_const.mul ((AdSBTZSpace.continuous_x₀ φ₁ ζ).comp continuous_subtype_val)

theorem continuous_yc : Continuous (yc : region φ₁ ζ b → ℝ) :=
  (AdSBTZSpace.continuous_y₁ φ₁ ζ).comp continuous_subtype_val

theorem continuous_tc : Continuous (tc : region φ₁ ζ b → ℝ) :=
  ((continuous_const.sub (continuous_xc.pow 2)).add (continuous_yc.pow 2)).sqrt

theorem continuous_nA : Continuous (nA : region φ₁ ζ b → ℝ) :=
  (continuous_const.add continuous_tc).div (continuous_xc.sub continuous_yc)
    fun z => (region_pos z).1.ne'

theorem continuous_nB : Continuous (nB : region φ₁ ζ b → ℝ) :=
  (continuous_const.add continuous_tc).div (continuous_xc.add continuous_yc)
    fun z => (region_pos z).2.ne'

theorem tc_nonneg (z : region φ₁ ζ b) : 0 ≤ tc z := Real.sqrt_nonneg _

theorem nA_pos (z : region φ₁ ζ b) : 0 < nA z := div_pos (by linarith [tc_nonneg z]) (region_pos z).1

theorem nB_pos (z : region φ₁ ζ b) : 0 < nB z := div_pos (by linarith [tc_nonneg z]) (region_pos z).2

variable (hζ : 0 < ζ)

/-- The part of the quadric over the region less the line. -/
abbrev wedge (b : Bool) : Opens (kModel (-1) 2) := adsBTZWedge (adsBTZSign b) 1 1

theorem mem_wedge_iff {q : kModel (-1) 2} : q ∈ wedge b ↔
    |(q : KAmb 2).2.2 1| < (q : KAmb 2).2.1 ∧ |(q : KAmb 2).2.2 0| < adsBTZSign b * (q : KAmb 2).1 := by
  rw [wedge, mem_adsBTZWedge_iff]
  refine and_congr_right fun _ => ⟨And.left, fun h => ⟨h, ?_⟩⟩
  rw [one_mul, one_mul]; exact (le_abs_self _).trans_lt h

/-- The class of a point of the wedge, in the region. -/
def cls (φ₁ : ℝ) (q : wedge b) : region φ₁ ζ b :=
  ⟨adsBTZQuadClass φ₁ hζ q, adsBTZQuadClass_mem_rayOpens φ₁ hζ q.2⟩

theorem xy_cls (q : wedge b) :
    xc (cls hζ φ₁ q) = adsBTZSign b * ((q : kModel (-1) 2) : KAmb 2).1 ∧
      yc (cls hζ φ₁ q) = ((q : kModel (-1) 2) : KAmb 2).2.2 0 := by
  obtain ⟨h1, h2⟩ := x₀_y₁_adsBTZQuadClass φ₁ hζ (Or.inl (adsLiftE_mem q.2.1).1)
    ((abs_nonneg _).trans_lt q.2.1).le
  exact ⟨congrArg _ h1, h2⟩

/-- **The four null coordinates of a point of the wedge.** -/
theorem null_cls (q : wedge b) :
    let v : KAmb 2 := (q : kModel (-1) 2)
    0 < v.2.1 + v.2.2 1 ∧ 0 < v.2.1 - v.2.2 1 ∧ 0 < tc (cls hζ φ₁ q) ∧
    tc (cls hζ φ₁ q) ^ 2 = (v.2.1 + v.2.2 1) * (v.2.1 - v.2.2 1) ∧
    (xc (cls hζ φ₁ q) + yc (cls hζ φ₁ q)) * (xc (cls hζ φ₁ q) - yc (cls hζ φ₁ q)) =
      1 - tc (cls hζ φ₁ q) ^ 2 := by
  intro v
  obtain ⟨h1, h2⟩ := abs_lt.1 q.2.1
  have a1 : 0 < v.2.1 + v.2.2 1 := by linarith
  have a2 : 0 < v.2.1 - v.2.2 1 := by linarith
  have hv := (mem_kModel_coord _).1 q.1.2
  obtain ⟨e1, e2⟩ := xy_cls (φ₁ := φ₁) hζ q
  have e : 1 - xc (cls hζ φ₁ q) ^ 2 + yc (cls hζ φ₁ q) ^ 2 =
      (v.2.1 + v.2.2 1) * (v.2.1 - v.2.2 1) := by
    rw [e1, e2]
    linear_combination -hv - (v.1 ^ 2) * adsBTZ_sign_mul_self (adsBTZSign_eq b)
  have h0 := mul_pos a1 a2
  have h3 : tc (cls hζ φ₁ q) ^ 2 = (v.2.1 + v.2.2 1) * (v.2.1 - v.2.2 1) := by
    rw [tc, Real.sq_sqrt (by rw [e]; exact h0.le), e]
  exact ⟨a1, a2, by rw [tc, e]; exact Real.sqrt_pos.2 h0, h3, by rw [h3, ← e]; ring⟩

/-- The polar form and the time form of two points of the wedge, in the null coordinates. -/
theorem polar_cls (q q' : wedge b) (h : Tow b (KLe (-1)) ((q : kModel (-1) 2) : KAmb 2) (q' : kModel (-1) 2)) :
    let v : KAmb 2 := (q : kModel (-1) 2)
    let v' : KAmb 2 := (q' : kModel (-1) 2)
    (xc (cls hζ φ₁ q) + yc (cls hζ φ₁ q)) * (xc (cls hζ φ₁ q') - yc (cls hζ φ₁ q')) +
      (xc (cls hζ φ₁ q) - yc (cls hζ φ₁ q)) * (xc (cls hζ φ₁ q') + yc (cls hζ φ₁ q')) +
      (v.2.1 + v.2.2 1) * (v'.2.1 - v'.2.2 1) + (v.2.1 - v.2.2 1) * (v'.2.1 + v'.2.2 1) =
        2 * kPolar (-1) v v' ∧ kPolar (-1) v v' ≤ 1 ∧
    0 ≤ ((xc (cls hζ φ₁ q') + yc (cls hζ φ₁ q')) + (xc (cls hζ φ₁ q') - yc (cls hζ φ₁ q'))) *
        ((v.2.1 + v.2.2 1) + (v.2.1 - v.2.2 1)) -
      ((xc (cls hζ φ₁ q) + yc (cls hζ φ₁ q)) + (xc (cls hζ φ₁ q) - yc (cls hζ φ₁ q))) *
        ((v'.2.1 + v'.2.2 1) + (v'.2.1 - v'.2.2 1)) := by
  intro v v'
  obtain ⟨e1, e2⟩ := xy_cls (φ₁ := φ₁) hζ q
  obtain ⟨e1', e2'⟩ := xy_cls (φ₁ := φ₁) hζ q'
  have hη := adsBTZ_sign_mul_self (adsBTZSign_eq b)
  rw [e1, e2, e1', e2']
  refine ⟨?_, ?_, ?_⟩
  · rw [kPolar_coord]; linear_combination 2 * v.1 * v'.1 * hη
  · cases b
    · have := ((kle_neg_iff (by norm_num) q'.1.2 q.1.2).1 h).2.1
      rwa [kPolar_comm] at this
    · exact ((kle_neg_iff (by norm_num) q.1.2 q'.1.2).1 h).2.1
  · cases b
    · have := ((kle_neg_iff (by norm_num) q'.1.2 q.1.2).1 h).2.2
      simp only [adsTime] at this
      simp only [adsBTZSign, cond_false]
      nlinarith
    · have := ((kle_neg_iff (by norm_num) q.1.2 q'.1.2).1 h).2.2
      simp only [adsTime] at this
      simp only [adsBTZSign, cond_true]
      nlinarith

/-- **Causally related points of the wedge**: the one towards the line is nearer it. -/
theorem closer_cls (q q' : wedge b)
    (h : Tow b (KLe (-1)) ((q : kModel (-1) 2) : KAmb 2) (q' : kModel (-1) 2)) :
    Closer nA nB tc (cls hζ φ₁ q) (cls hζ φ₁ q') := by
  obtain ⟨p1, p2, t1, t2, t3⟩ := null_cls (φ₁ := φ₁) hζ q
  obtain ⟨p1', p2', t1', t2', t3'⟩ := null_cls (φ₁ := φ₁) hζ q'
  obtain ⟨k1, k2, k3⟩ := polar_cls (φ₁ := φ₁) hζ q q' h
  obtain ⟨n1, m1⟩ := region_pos (cls hζ φ₁ q)
  obtain ⟨n1', m1'⟩ := region_pos (cls hζ φ₁ q')
  have hex : ((q : kModel (-1) 2) : KAmb 2) = (q' : kModel (-1) 2) → cls hζ φ₁ q' = cls hζ φ₁ q :=
    fun e => congrArg _ (Subtype.ext (Subtype.ext e.symm))
  obtain ⟨e1, e2⟩ := xy_cls (φ₁ := φ₁) hζ q
  obtain ⟨e1', e2'⟩ := xy_cls (φ₁ := φ₁) hζ q'
  rw [Closer, nA, nB, nA, nB]
  set z := cls hζ φ₁ q
  set z' := cls hζ φ₁ q'
  set v : KAmb 2 := ((q : kModel (-1) 2) : KAmb 2)
  set v' : KAmb 2 := ((q' : kModel (-1) 2) : KAmb 2)
  have hsq := tau_sq_le m1 n1 p1 p2 m1' n1' p1' p2' (by rw [t3, t2]; ring) (by rw [t3', t2']; ring)
    (by linarith) k3
  rw [← t2, ← t2'] at hsq
  have hTT : tc z' ≤ tc z := (pow_le_pow_iff_left₀ t1'.le t1.le two_ne_zero).1 hsq
  have hAM := two_mul_le p1 p2 p1' p2' t2 t2'
  have hT1 : tc z < 1 := by nlinarith [mul_pos m1 n1]
  have hP : (xc z + yc z) * (xc z' - yc z') + (xc z - yc z) * (xc z' + yc z') ≤
      2 * (1 - tc z * tc z') := by linarith
  have a1 := null_le t1.le hT1 n1 n1' t3 t3' hTT hP
  have a2 := null_le t1.le hT1 m1 m1' (by linarith) (by linarith) hTT
    (m := xc z - yc z) (m' := xc z' - yc z') (by linarith)
  refine ⟨?_, ?_, hTT, fun h1 h2 => hex ?_⟩
  · rw [div_le_div_iff₀ n1' n1]; linarith
  · rw [div_le_div_iff₀ m1' m1]; linarith
  · rw [div_eq_div_iff n1'.ne' n1.ne'] at h1
    rw [div_eq_div_iff m1'.ne' m1.ne'] at h2
    obtain ⟨m2, n2, p3, q3⟩ := eq_of_null t1 t1' p1 p2 p1' p2' t3 t3' t2 t2' h1 h2 (by linarith)
    refine kAmb_two_ext ?_ (by linarith) (by rw [← e2, ← e2']; linarith) (by linarith)
    have hη := adsBTZ_sign_mul_self (adsBTZSign_eq b)
    have hx : xc z = xc z' := by linarith
    rw [e1, e1'] at hx
    exact mul_left_cancel₀ (fun h => by rw [h] at hη; norm_num at hη) hx

/-- Chronologically related points: both functions decrease strictly. -/
theorem strict_cls (q q' : wedge b)
    (h : Tow b (KLt (-1)) ((q : kModel (-1) 2) : KAmb 2) (q' : kModel (-1) 2)) :
    nA (cls hζ φ₁ q') < nA (cls hζ φ₁ q) ∧ nB (cls hζ φ₁ q') < nB (cls hζ φ₁ q) := by
  have hle : Tow b (KLe (-1)) ((q : kModel (-1) 2) : KAmb 2) (q' : kModel (-1) 2) := by
    cases b
    · exact KLt.kle h
    · exact KLt.kle h
  have hP1 : kPolar (-1) ((q : kModel (-1) 2) : KAmb 2) (q' : kModel (-1) 2) < 1 := by
    cases b
    · have := ((klt_neg_iff (by norm_num) q'.1.2 q.1.2).1 h).1
      rw [kPolar_comm] at this; nlinarith
    · have := ((klt_neg_iff (by norm_num) q.1.2 q'.1.2).1 h).1
      nlinarith
  obtain ⟨p1, p2, t1, t2, t3⟩ := null_cls (φ₁ := φ₁) hζ q
  obtain ⟨p1', p2', t1', t2', t3'⟩ := null_cls (φ₁ := φ₁) hζ q'
  obtain ⟨k1, -, -⟩ := polar_cls (φ₁ := φ₁) hζ q q' hle
  have hTT := (closer_cls (φ₁ := φ₁) hζ q q' hle).2.2.1
  obtain ⟨n1, m1⟩ := region_pos (cls hζ φ₁ q)
  obtain ⟨n1', m1'⟩ := region_pos (cls hζ φ₁ q')
  rw [nA, nB, nA, nB]
  set z := cls hζ φ₁ q
  set z' := cls hζ φ₁ q'
  have hAM := two_mul_le p1 p2 p1' p2' t2 t2'
  have hT1 : tc z < 1 := by nlinarith [mul_pos m1 n1]
  have a1 := null_lt t1.le hT1 n1 n1' t3 t3' hTT (by linarith)
  have a2 := null_lt t1.le hT1 m1 m1' (by linarith) (by linarith) hTT
    (m := xc z - yc z) (m' := xc z' - yc z') (by linarith)
  exact ⟨by rw [div_lt_div_iff₀ n1' n1]; linarith, by rw [div_lt_div_iff₀ m1' m1]; linarith⟩

end Region

/-! ## 5. The structure of the region, and its causal curves -/

section Curves

variable (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (b : Bool)

/-- **The structure of the region**: that of `ℬ` (DEC-317), restricted. -/
def str : SingularKStructure (-1) (region φ₁ ζ b) :=
  (adsBTZSpaceStructure φ₁ hζ).restrictOpens (region φ₁ ζ b)

theorem sing_str : (str φ₁ hζ b).sing = lineIn φ₁ ζ b := by
  rw [str, SingularChartStructure.restrictOpens_sing, adsBTZSpaceStructure, adsBTZSpaceStructureOf_sing]
  have h := Set.disjoint_left.1 (disjoint_adsBTZRayOpens_line φ₁ hζ (m := 1) (ε := 1) (adsBTZSign_eq b))
  have e1 : adsBTZLine φ₁ ζ 1 = AdSBTZSpace.pastLine φ₁ ζ := if_pos rfl
  have e2 : adsBTZLine φ₁ ζ (-1) = AdSBTZSpace.futureLine φ₁ ζ := if_neg (by norm_num)
  ext z
  have hz := h z.2
  cases b
  · simp only [adsBTZSign, cond_false, e2] at hz
    simp only [lineIn, adsBTZSign, cond_false, e1, mem_preimage, mem_union]
    exact or_iff_left hz
  · simp only [adsBTZSign, cond_true, neg_neg, e1] at hz
    simp only [lineIn, adsBTZSign, cond_true, e2, mem_preimage, mem_union]
    exact or_iff_right hz

variable {φ₁ b}

include hζ in
theorem tc_of_mem {z : region φ₁ ζ b} (hz : z ∈ lineIn φ₁ ζ b) : tc z = 0 := by
  obtain ⟨c, hc⟩ := (mem_adsBTZLine_iff φ₁ hζ (adsBTZSign_eq b) _).1 hz
  obtain ⟨e1, -, e2, -⟩ := adsBTZEdge_coords c (adsBTZSign_eq b)
  have h1 : xc z = adsBTZSign b * (adsBTZSign b * √(1 + c ^ 2)) := by
    rw [xc, hc, AdSBTZSpace.x₀_mk, e1]
  have h2 : yc z = c := by rw [yc, hc, AdSBTZSpace.y₁_mk, e2]
  rw [← mul_assoc, adsBTZ_sign_mul_self (adsBTZSign_eq b), one_mul] at h1
  rw [tc, h1, h2, Real.sq_sqrt (by positivity)]
  simp

theorem exists_cls {z : region φ₁ ζ b} (hz : z ∉ lineIn φ₁ ζ b) : ∃ q : wedge b, cls hζ φ₁ q = z := by
  obtain ⟨q, hq, h⟩ := (adsBTZQuadClass_image_wedge φ₁ hζ (m := 1) (ε := 1)
    (adsBTZSign_eq b)).symm.subset ⟨z.2, hz⟩
  exact ⟨⟨q, hq⟩, Subtype.ext h⟩

theorem cls_notMem (q : wedge b) : cls hζ φ₁ q ∉ lineIn φ₁ ζ b := fun h => by
  have := (null_cls (φ₁ := φ₁) hζ q).2.2.1
  rw [tc_of_mem hζ h] at this
  exact lt_irrefl _ this

include hζ in
theorem tc_pos {z : region φ₁ ζ b} (hz : z ∉ lineIn φ₁ ζ b) : 0 < tc z := by
  obtain ⟨q, rfl⟩ := exists_cls hζ hz
  exact (null_cls hζ q).2.2.1

include hζ in
theorem isClosed_lineIn : IsClosed (lineIn φ₁ ζ b) := sing_str φ₁ hζ b ▸ (str φ₁ hζ b).isClosed_sing

/-- **The class map of the wedge is a local isomorphism.** -/
theorem isLocIso_cls [Nonempty (region φ₁ ζ b)] :
    (adsQuadricStructure.restrictOpens (wedge b)).IsLocIso (str φ₁ hζ b) (cls hζ φ₁) :=
  SingularChartStructure.IsLocIso.of_comp_isIsoEmbedding
    ((adsBTZSpaceStructure φ₁ hζ).isIsoEmbedding_restrictOpens_val (region φ₁ ζ b))
    (isLocIso_adsBTZQuadClass φ₁ hζ (wedge b) fun _ hq => hq.1)

/-- **A curve of the region lifts to the wedge** near a parameter off the line. -/
theorem exists_lift {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant (-1) R)
    {γ : ℝ → region φ₁ ζ b} (hc : ContinuousOn γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hsl : γ s ∉ lineIn φ₁ ζ b) (hγ : (str φ₁ hζ b).RegClause R γ s) :
    ∃ ε > 0, ∃ w : ℝ → wedge b, ∀ s₁ ∈ parWin s ε, cls hζ φ₁ (w s₁) = γ s₁ ∧
      ∀ s₂ ∈ parWin s ε, s₁ < s₂ →
        R ((w s₁ : kModel (-1) 2) : KAmb 2) ((w s₂ : kModel (-1) 2) : KAmb 2) := by
  haveI : Nonempty (region φ₁ ζ b) := ⟨γ s⟩
  obtain ⟨q, hq⟩ := exists_cls hζ hsl
  obtain ⟨ψ, hqψ, he, hI⟩ := isLocIso_cls (φ₁ := φ₁) hζ q
  have hst : γ s ∈ ψ.target := by rw [← hq, ← he hqψ]; exact ψ.map_source hqψ
  obtain ⟨e, he', ε₁, hε₁, hw⟩ := hI.symm.regClause hR hc hs hst (by rwa [sing_str]) hγ
  obtain ⟨ε₂, hε₂, hw₂⟩ := exists_parWin_mapsTo hc hs (ψ.open_target.mem_nhds hst)
  obtain ⟨f, hf, h, rfl⟩ := he'
  obtain rfl : f = OpenPartialHomeomorph.refl _ := hf
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t => ψ.symm (γ t), fun s₁ h₁ => ⟨?_, fun s₂ h₂ h12 => ?_⟩⟩
  · have ht := hw₂ s₁ (parWin_subset_of_le (min_le_right _ _) h₁)
    rw [← he (ψ.map_target ht), ψ.right_inv ht]
  · exact (hw s₁ (parWin_subset_of_le (min_le_left _ _) h₁)).2 s₂
      (parWin_subset_of_le (min_le_left _ _) h₂) h12

/-- **Two points of a space-like ray through the base point are not causally related.** -/
theorem eq_of_kle_kStraight {w : 𝕄} (hw : 0 < Causal.Flat.minkQ w) {c₁ c₂ : ℝ}
    (h : KLe (-1) (kStraight (-1) (c₁ • w)) (kStraight (-1) (c₂ • w))) : c₁ = c₂ := by
  have hP := ((kle_neg_iff (by norm_num) (kStraight_mem_kE (-1) _).1 (kStraight_mem_kE (-1) _).1).1 h).2.1
  have hQ : ∀ c : ℝ, Causal.Flat.minkQ (c • w) = c ^ 2 * Causal.Flat.minkQ w := fun c =>
    Causal.Flat.minkQ_smul c w
  set Q := Causal.Flat.minkQ w
  have hX : ∀ c : ℝ, 0 < kStrX (-1 * Causal.Flat.minkQ (c • w)) := fun c => by
    have : -1 * Causal.Flat.minkQ (c • w) ≤ 0 := by rw [hQ]; nlinarith [sq_nonneg c]
    rw [kStrX_of_nonpos this]; exact Real.sqrt_pos.2 (by linarith)
  have h1 := kStrX_sq_add (-1 * Causal.Flat.minkQ (c₁ • w))
  have h2 := kStrX_sq_add (-1 * Causal.Flat.minkQ (c₂ • w))
  have p1 := hX c₁
  have p2 := hX c₂
  have e : kPolar (-1) (kStraight (-1) (c₁ • w)) (kStraight (-1) (c₂ • w)) =
      kStrX (-1 * Causal.Flat.minkQ (c₁ • w)) * kStrX (-1 * Causal.Flat.minkQ (c₂ • w)) -
        (kStrM (-1 * Causal.Flat.minkQ (c₁ • w)) * c₁) *
          (kStrM (-1 * Causal.Flat.minkQ (c₂ • w)) * c₂) * Q := by
    simp only [kPolar, kStraight, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
      ← Causal.Flat.minkQ_eq_minkB]
    ring
  rw [e] at hP
  have hinj : c₁ • w = c₂ • w → c₁ = c₂ := fun h => by
    rw [← sub_eq_zero, ← sub_smul] at h
    rcases smul_eq_zero.1 h with h | h
    · linarith
    · rw [show Q = 0 by simp [Q, h, Causal.Flat.minkQ]] at hw; exact absurd hw (lt_irrefl _)
  refine hinj (kStraight_injective (-1) ?_)
  rw [kStraight, kStraight]
  rw [hQ] at h1 h2
  set X₁ := kStrX (-1 * Causal.Flat.minkQ (c₁ • w))
  set X₂ := kStrX (-1 * Causal.Flat.minkQ (c₂ • w))
  set M₁ := kStrM (-1 * Causal.Flat.minkQ (c₁ • w))
  set M₂ := kStrM (-1 * Causal.Flat.minkQ (c₂ • w))
  rw [← hQ] at h1 h2
  change X₁ ^ 2 + M₁ ^ 2 * (-1 * _) = 1 at h1
  change X₂ ^ 2 + M₂ ^ 2 * (-1 * _) = 1 at h2
  rw [hQ] at h1 h2
  have h3 : (X₁ * X₂) ^ 2 ≤ (1 + (M₁ * c₁) * (M₂ * c₂) * Q) ^ 2 :=
    pow_le_pow_left₀ (mul_pos p1 p2).le (by linarith) 2
  have e1 : X₁ ^ 2 = 1 + (M₁ * c₁) ^ 2 * Q := by linear_combination h1
  have e2 : X₂ ^ 2 = 1 + (M₂ * c₂) ^ 2 * Q := by linear_combination h2
  have h4 : Q * (M₁ * c₁ - M₂ * c₂) ^ 2 ≤ 0 := by
    rw [mul_pow, e1, e2] at h3; nlinarith
  have h5 : M₁ * c₁ = M₂ * c₂ := by
    have : (M₁ * c₁ - M₂ * c₂) ^ 2 = 0 := by nlinarith [sq_nonneg (M₁ * c₁ - M₂ * c₂)]
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  refine Prod.ext ?_ ?_
  · refine (pow_left_inj₀ p1.le p2.le two_ne_zero).1 ?_
    rw [e1, e2, h5]
  · show M₁ • c₁ • w = M₂ • c₂ • w
    rw [smul_smul, smul_smul, h5]

/-- The class of record of the points of the line. -/
theorem hasLineClass_lineIn {z : region φ₁ ζ b} (hz : z ∈ lineIn φ₁ ζ b) :
    (str φ₁ hζ b).HasLineClass z {adsBTZLineType (adsBTZSign b)} := by
  obtain ⟨L, i, K, Δ, h, e⟩ := hasLineClass_adsBTZLine φ₁ (half_pos hζ)
    (by linarith : 2 * (ζ / 2) ≤ ζ) (adsBTZSign_eq b) hz
  rw [antiClass_adsBTZLineType] at e
  exact ⟨L, i, K, Δ, h.restrictOpens, e⟩

/-- Every link of a point of the line is that of the line. -/
theorem linkType_lineIn {z : region φ₁ ζ b} (hz : z ∈ lineIn φ₁ ζ b) {L : Type} [TopologicalSpace L]
    {K : GammaLinkCircle L} {Δ : K.DevData} (h : (str φ₁ hζ b).IsSingLinePointVia z Δ) :
    K.linkType = adsBTZLineType (adsBTZSign b) := by
  have h1 := (hasLineClass_lineIn hζ hz).unique ⟨L, inferInstance, K, Δ, h, rfl⟩
  have h2 := K.linkType.mem_antiClass_self
  rw [← h1] at h2
  exact h2

/-- The line type of the points of the line. -/
theorem hasLineType_lineIn {z : region φ₁ ζ b} (hz : z ∈ lineIn φ₁ ζ b) :
    (str φ₁ hζ b).HasLineType z (bif b then .btzFuture else .btzPast) := by
  obtain ⟨L, i, K, Δ, h, -⟩ := hasLineClass_lineIn hζ hz
  refine ⟨L, i, K, Δ, h, ?_⟩
  rw [linkType_lineIn hζ hz h]
  cases b
  · simp [adsBTZLineType, adsBTZSign, LinkType.toLine]
  · have : ¬ (-1 : ℝ) = 1 := by norm_num
    simp [adsBTZLineType, adsBTZSign, LinkType.toLine, this]

theorem minkQ_pos_lineIn {z : region φ₁ ζ b} (hz : z ∈ lineIn φ₁ ζ b) {L : Type} [TopologicalSpace L]
    {K : GammaLinkCircle L} {Δ : K.DevData} (h : (str φ₁ hζ b).IsSingLinePointVia z Δ) :
    0 < Causal.Flat.minkQ (K.pt : 𝕄) := by
  have h1 : K.HasType (adsBTZLineType (adsBTZSign b)) := linkType_lineIn hζ hz h ▸ K.hasType_linkType
  obtain ⟨θ, -, E, D, f, -, hT⟩ := h1
  have hr : HS.region K.pt = .deSitter := by
    unfold adsBTZLineType at hT
    split_ifs at hT <;> exact hT.1
  by_contra hn
  unfold HS.region at hr
  rw [if_neg hn] at hr
  split_ifs at hr

/-- **A causal curve does not move along the line.** -/
theorem line_const {γ : ℝ → region φ₁ ζ b} (hγ : (str φ₁ hζ b).IsCurve (KLe (-1)) γ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsl : γ s ∈ lineIn φ₁ ζ b) :
    ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ → γ s₁ ∈ lineIn φ₁ ζ b →
      γ s₂ ∈ lineIn φ₁ ζ b → γ s₂ = γ s₁ := by
  have hsing := sing_str φ₁ hζ b
  obtain ⟨L₀, i₀, K₀, Δ₀, h₀, -⟩ := hasLineClass_lineIn hζ hsl
  obtain ⟨L, tL, K, Δ, φ, hφ, ε, hε, hsrc, hw⟩ :=
    ((SingularChartStructure.isCurve_iff).1 hγ).2.2 s hs ⟨hsing ▸ hsl, L₀, i₀, K₀, Δ₀, h₀⟩
  haveI := K.nonempty
  have hsw : s ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs⟩
  have hQ := minkQ_pos_lineIn hζ hsl (hφ.isSingLinePointVia (hsrc s hsw) (hsing ▸ hsl))
  refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 l1 l2 => ?_⟩
  have k1 := (hφ.1 _ (hsrc s₁ h₁)).2 (hsing ▸ l1)
  have k2 := (hφ.1 _ (hsrc s₂ h₂)).2 (hsing ▸ l2)
  have h := hw s₁ h₁ s₂ h₂ h12 (Or.inl (hsing ▸ l1)) _ _ (Or.inr ⟨k1, rfl⟩) (Or.inr ⟨k2, rfl⟩)
  rw [Δ.kSuspStructure_sing_eq] at k1 k2
  obtain ⟨c₁, e₁⟩ := k1
  obtain ⟨c₂, e₂⟩ := k2
  rw [GammaLinkCircle.lineVal, GammaLinkCircle.lineVal, ← e₁, ← e₂, pageA_singLine,
    pageA_singLine] at h
  refine (φ.injOn (hsrc s₁ h₁) (hsrc s₂ h₂) ?_).symm
  rw [← e₁, ← e₂, eq_of_kle_kStraight hQ h]

/-- The parameter, reversed for a line in the past. -/
def rev (b : Bool) (s : ℝ) : ℝ := bif b then s else 1 - s

theorem rev_mem {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : rev b s ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ⟨by simp only [rev, cond_false]; linarith [hs.2], by simp only [rev, cond_false]; linarith [hs.1]⟩
  · exact hs

theorem rev_rev (b : Bool) (s : ℝ) : rev b (rev b s) = s := by cases b <;> simp [rev]

theorem continuous_rev (b : Bool) : Continuous (rev b) := by
  cases b
  · exact continuous_const.sub continuous_id
  · exact continuous_id

/-- **Every causal curve, run towards the line, is inward.** -/
theorem isInward_of_isCurve {γ : ℝ → region φ₁ ζ b} (hγ : (str φ₁ hζ b).IsCurve (KLe (-1)) γ) :
    IsInward nA nB tc (lineIn φ₁ ζ b) (γ ∘ rev b) := by
  have hwin : ∀ {s s₁ ε : ℝ}, s₁ ∈ Icc (0 : ℝ) 1 → |s₁ - s| < ε → rev b s₁ ∈ parWin (rev b s) ε := by
    intro s s₁ ε h h'
    obtain ⟨h1, h2⟩ := abs_lt.1 h'
    refine ⟨?_, rev_mem h⟩
    cases b
    · constructor <;> simp only [rev, cond_false] <;> linarith
    · constructor <;> simp only [rev, cond_true] <;> linarith
  refine ⟨hγ.1.comp (continuous_rev b).continuousOn fun s hs => rev_mem hs, fun s hs hsl => ?_,
    fun s hs hsl => ?_⟩
  · obtain ⟨ε, hε, w, hw⟩ := exists_lift hζ (isKInvariant_kle (-1)) hγ.1 (rev_mem hs) hsl
      (hγ.2.1 _ (rev_mem hs) (by rwa [sing_str]))
    refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ k1 k2 h12 => ?_⟩
    rcases h12.eq_or_lt with rfl | h12
    · exact Closer.refl _
    have p1 := hw _ (hwin h₁ k1)
    have p2 := hw _ (hwin h₂ k2)
    show Closer nA nB tc (γ (rev b s₁)) (γ (rev b s₂))
    rw [← p1.1, ← p2.1]
    refine closer_cls hζ _ _ ?_
    cases b
    · exact p2.2 _ (hwin h₁ k1) (by simp only [rev, cond_false]; linarith)
    · exact p1.2 _ (hwin h₂ k2) (by simpa only [rev, cond_true])
  · obtain ⟨ε, hε, hw⟩ := line_const hζ hγ (rev_mem hs) hsl
    refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ k1 k2 h12 l1 l2 => ?_⟩
    rcases h12.eq_or_lt with rfl | h12
    · rfl
    cases b
    · exact (hw _ (hwin h₂ k2) _ (hwin h₁ k1) (by simp only [rev, cond_false]; linarith) l2 l1).symm
    · exact hw _ (hwin h₁ k1) _ (hwin h₂ k2) (by simpa only [rev, cond_true]) l1 l2

end Curves

/-! ## 6. The relations of the region -/

section Relations

variable {φ₁ : ℝ} {ζ : ℝ} (hζ : 0 < ζ) {b : Bool}

include hζ in
theorem t2Space_region : T2Space (region φ₁ ζ b) := by
  haveI := t2Space_adsBTZSpace φ₁ hζ
  infer_instance

/-- **Along a causal curve the region is run towards the line.** -/
theorem closer_of_isCurve {γ : ℝ → region φ₁ ζ b} (hγ : (str φ₁ hζ b).IsCurve (KLe (-1)) γ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Closer nA nB tc (γ (rev b s)) (γ (rev b t)) := by
  haveI := t2Space_region (φ₁ := φ₁) hζ (b := b)
  exact (isInward_of_isCurve hζ hγ).closer continuous_nA continuous_nB continuous_tc
    (isClosed_lineIn hζ) (fun _ => tc_of_mem hζ) (fun _ => tc_pos hζ) hs hst ht

/-- **`x ≤ y`: the one towards the line is nearer it.** -/
theorem closer_of_le {U : Opens (region φ₁ ζ b)} {x y : region φ₁ ζ b}
    (h : (str φ₁ hζ b).precausality.le U x y) : Tow b (Closer nA nB tc) x y := by
  rw [SingularChartStructure.precausality_le_iff] at h
  have key : ∀ {x y}, CurveJoin ((str φ₁ hζ b).IsCurve (KLe (-1))) U x y →
      Tow b (Closer nA nB tc) x y := by
    rintro x y ⟨γ, hγ, -, rfl, rfl⟩
    have := closer_of_isCurve hζ hγ le_rfl zero_le_one le_rfl
    cases b
    · simpa [rev, Tow] using this
    · simpa [rev, Tow] using this
  induction h with
  | single h => exact key h
  | tail _ h ih =>
    have k := key h
    cases b
    · exact Closer.trans k ih
    · exact Closer.trans ih k

/-- A point of the line has nothing before it on its side, for `≪`. -/
theorem lt_false_of_mem_line {U : Opens (region φ₁ ζ b)} {x y : region φ₁ ζ b} (hy : y ∈ lineIn φ₁ ζ b)
    (h : Tow b (TransGen (CurveJoin ((str φ₁ hζ b).IsCurve (KLt (-1))) U)) y x) : False := by
  have hl := hasLineType_lineIn hζ hy
  cases b
  · have h' := (str φ₁ hζ false).precausality.lt_mono (le_top : U ≤ ⊤) (x := x) (y := y) h
    exact eq_empty_iff_forall_notMem.1 (Iminus_eq_empty (Or.inl hl)) x ⟨y, rfl, h'⟩
  · have h' := (str φ₁ hζ true).precausality.lt_mono (le_top : U ≤ ⊤) (x := y) (y := x) h
    exact eq_empty_iff_forall_notMem.1 (Iplus_eq_empty (Or.inl hl)) x ⟨y, rfl, h'⟩

/-- **The point `v` of the quadric under a point `y` of the line**, its foot: the classes of the points
of the wedge near `v` are the points near `y` off the line. -/
def IsFoot (y : region φ₁ ζ b) (v : kModel (-1) 2) : Prop :=
    (v : KAmb 2).2.1 = 0 ∧ (v : KAmb 2).2.2 1 = 0 ∧ xc y = adsBTZSign b * (v : KAmb 2).1 ∧
    yc y = (v : KAmb 2).2.2 0 ∧
    (∀ O ∈ 𝓝 v, ∀ᶠ z in 𝓝 y, z ∉ lineIn φ₁ ζ b →
      ∃ q : wedge b, (q : kModel (-1) 2) ∈ O ∧ cls hζ φ₁ q = z) ∧
    ∀ N ∈ 𝓝 y, ∃ O ∈ 𝓝 v, ∀ q : wedge b, (q : kModel (-1) 2) ∈ O → cls hζ φ₁ q ∈ N

theorem exists_foot {y : region φ₁ ζ b} (hy : y ∈ lineIn φ₁ ζ b) :
    ∃ v : kModel (-1) 2, IsFoot hζ y v := by
  have hη := adsBTZSign_eq b
  have hηη := adsBTZ_sign_mul_self hη
  obtain ⟨c, hc⟩ := (mem_adsBTZLine_iff φ₁ hζ hη _).1 hy
  obtain ⟨e1, e2, e3, e4⟩ := adsBTZEdge_coords c hη
  set w : AdSCover 2 := AdSCover.mk (Real.arccos (adsBTZSign b)) (c • eSp 0) with hw
  have hwl : w ∈ adsInstLift ∪ adsConjGeod adsInstLift := by
    have : w ∈ adsBTZHat := mem_adsBTZHat_iff.2 (Or.inr ⟨c, _, hη, rfl⟩)
    exact this.resolve_left (adsBTZEdge_notMem c hη)
  have hv0 : (adsCover w : KAmb 2).2.1 = 0 := by rw [coe_adsCover]; exact e2
  have hv1 : (adsCover w : KAmb 2).2.2 1 = 0 := by rw [coe_adsCover]; exact e4
  have hv2 : (adsCover w : KAmb 2).2.2 0 = c := by rw [coe_adsCover]; exact e3
  have hv3 : (adsCover w : KAmb 2).1 = adsBTZSign b * √(1 + c ^ 2) := by rw [coe_adsCover]; exact e1
  have hpos : 0 < adsBTZSign b * (adsCover w : KAmb 2).1 := by
    rw [hv3, ← mul_assoc, hηη, one_mul]; exact adsBTZ_sqrt_pos c
  have hlift : adsLiftE (adsCover w : KAmb 2) = w := by
    rw [adsLiftE_of_mem_line hη hv0 hv1 hpos, hv2]
  have hcls : adsBTZQuadClass φ₁ hζ (adsCover w) = y := by
    rw [adsBTZQuadClass, hlift, hc]
    exact adsBTZClass_coe φ₁ hζ ⟨w, adsBTZEdge_mem_closure_adsBTZW φ₁ hζ c hη⟩
  refine ⟨adsCover w, hv0, hv1, ?_, ?_, fun O hO => ?_, fun N hN => ?_⟩
  · rw [xc, hc, AdSBTZSpace.x₀_mk, coe_adsCover]
  · rw [yc, hc, AdSBTZSpace.y₁_mk, hv2, e3]
  · obtain ⟨O', hO'O, hO', hvO⟩ := mem_nhds_iff.1 hO
    have h := eventually_mk_mem_of_mem_line φ₁ hζ
      (p := ⟨w, adsBTZEdge_mem_closure_adsBTZW φ₁ hζ c hη⟩) hwl
      (hO'.preimage continuous_adsCover) hvO
    rw [← hc] at h
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with z hz hzl
    obtain ⟨p, hp⟩ := AdSBTZSpace.mk_surjective φ₁ ζ z
    have hpO := hz p hp
    have hzs : (z : AdSBTZSpace φ₁ ζ) ∉ AdSBTZSpace.pastLine φ₁ ζ ∪ AdSBTZSpace.futureLine φ₁ ζ := by
      rw [← adsBTZSpaceStructureOf_sing φ₁ (half_pos hζ) (by linarith : 2 * (ζ / 2) ≤ ζ)]
      intro h
      exact hzl (sing_str φ₁ hζ b ▸ (h : z ∈ (str φ₁ hζ b).sing))
    have hpE := (AdSBTZSpace.mk_mem_compl_lines_iff φ₁ hζ p).1 (hp ▸ hzs)
    have hpt := (mem_adsGeodDomain_iff_time (p : AdSCover 2)).1 hpE
    have e : adsBTZQuadClass φ₁ hζ (adsCover (p : AdSCover 2)) = z := by
      rw [adsBTZQuadClass, coe_adsCover, adsLiftE_adsCoverMap hpt.1.le hpt.2.1.le, adsBTZClass_coe, hp]
    have hq : adsCover (p : AdSCover 2) ∈ wedge b := by
      refine mem_wedge_iff.2 ⟨hpt.2.2, ?_⟩
      have := z.2.1
      rw [← hp, AdSBTZSpace.x₀_mk, AdSBTZSpace.y₁_mk] at this
      rw [coe_adsCover]; exact this
    exact ⟨⟨_, hq⟩, hO'O hpO, Subtype.ext e⟩
  · obtain ⟨N', hN', hNN⟩ := mem_nhds_induced _ _ _ |>.1 hN
    rw [← hcls] at hN'
    have hcont : ContinuousWithinAt (fun q : kModel (-1) 2 => adsBTZQuadClass φ₁ hζ q)
        {q | adsLiftE (q : KAmb 2) ∈ adsBTZHat} (adsCover w) :=
      ((continuousOn_adsBTZClass φ₁ hζ).comp
        (continuous_adsLiftE.comp continuous_subtype_val).continuousOn fun _ h => h)
        _ (adsLiftE_mem_hat hη hv0 hv1 hpos)
    obtain ⟨O, hO, hOs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hcont hN')
    exact ⟨O, hO, fun q hq => hNN (hOs ⟨hq, Or.inl (adsLiftE_mem q.2.1).1⟩)⟩

end Relations

/-! ## 7. The Causality of the region -/

section Open

variable {φ₁ : ℝ} {ζ : ℝ} (hζ : 0 < ζ) {b : Bool}

/-- **The class of a time-like curve of the wedge is a time-like curve of the region.** -/
theorem isCurve_cls {w : ℝ → wedge b} (hc : ContinuousOn w (Icc 0 1))
    (hw : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ →
      KLt (-1) ((w s₁ : kModel (-1) 2) : KAmb 2) ((w s₂ : kModel (-1) 2) : KAmb 2)) :
    (str φ₁ hζ b).IsCurve (KLt (-1)) fun s => cls hζ φ₁ (w s) := by
  haveI : Nonempty (region φ₁ ζ b) := ⟨cls hζ φ₁ (w 0)⟩
  haveI : Nonempty (wedge b) := ⟨w 0⟩
  have hreg : ∀ s, cls hζ φ₁ (w s) ∉ (str φ₁ hζ b).sing := fun s => by
    rw [sing_str]; exact cls_notMem hζ _
  have hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ψ : OpenPartialHomeomorph (wedge b) (region φ₁ ζ b),
      w s ∈ ψ.source ∧ EqOn ψ (cls hζ φ₁) ψ.source ∧
      (adsQuadricStructure.restrictOpens (wedge b)).IsIso (str φ₁ hζ b) ψ :=
    fun s _ => isLocIso_cls (φ₁ := φ₁) hζ (w s)
  refine ⟨fun s hs => ?_, fun s hs _ => ?_, fun s _ hl => absurd hl.1 (hreg s)⟩
  · obtain ⟨ψ, h1, h2, -⟩ := hloc s hs
    have : ContinuousAt (cls hζ φ₁) (w s) :=
      (ψ.continuousAt h1).congr (h2.eventuallyEq_of_mem (ψ.open_source.mem_nhds h1))
    exact this.comp_continuousWithinAt (hc s hs)
  · obtain ⟨ψ, h1, h2, h3⟩ := hloc s hs
    have hr : (adsQuadricStructure.restrictOpens (wedge b)).RegClause (KLt (-1)) w s :=
      ⟨_, ⟨OpenPartialHomeomorph.refl _, rfl, ‹_›, rfl⟩, 1, one_pos, fun s₁ k₁ =>
        ⟨by rw [OpenPartialHomeomorph.subtypeRestr_source]; trivial,
          fun s₂ k₂ h12 => hw s₁ k₁.2 s₂ k₂.2 h12⟩⟩
    obtain ⟨e, he, ε, hε, hwin⟩ := h3.regClause (isKInvariant_klt (-1)) hc hs h1
      (fun h => h) hr
    obtain ⟨ε', hε', hwin'⟩ := exists_parWin_mapsTo hc hs (ψ.open_source.mem_nhds h1)
    refine ⟨e, he, min ε ε', lt_min hε hε', fun s₁ k₁ => ?_⟩
    have e1 := h2 (hwin' s₁ (parWin_subset_of_le (min_le_right _ _) k₁))
    have a := hwin s₁ (parWin_subset_of_le (min_le_left _ _) k₁)
    refine ⟨by show cls hζ φ₁ (w s₁) ∈ e.source; rw [← e1]; exact a.1, fun s₂ k₂ h12 => ?_⟩
    have e2 := h2 (hwin' s₂ (parWin_subset_of_le (min_le_right _ _) k₂))
    show KLt (-1) (e (cls hζ φ₁ (w s₁)) : KAmb 2) (e (cls hζ φ₁ (w s₂)))
    rw [← e1, ← e2]
    exact a.2 s₂ (parWin_subset_of_le (min_le_left _ _) k₂) h12

include hζ in
/-- **A short time-like chord near the foot of a point of the line stays in the wedge.** -/
theorem exists_chord {v : kModel (-1) 2} (h0 : (v : KAmb 2).2.1 = 0) (h1 : (v : KAmb 2).2.2 1 = 0)
    (h2 : 0 < adsBTZSign b * (v : KAmb 2).1) {O : Set (kModel (-1) 2)} (hO : O ∈ 𝓝 v) :
    ∃ O' ∈ 𝓝 v, ∀ q q' : wedge b, (q : kModel (-1) 2) ∈ O' → (q' : kModel (-1) 2) ∈ O' →
      KLt (-1) ((q : kModel (-1) 2) : KAmb 2) ((q' : kModel (-1) 2) : KAmb 2) →
      ∃ w : ℝ → wedge b, Continuous w ∧ w 0 = q ∧ w 1 = q' ∧
        (∀ s ∈ Icc (0 : ℝ) 1, (w s : kModel (-1) 2) ∈ O) ∧
        ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ →
          KLt (-1) ((w s₁ : kModel (-1) 2) : KAmb 2) ((w s₂ : kModel (-1) 2) : KAmb 2) := by
  obtain ⟨c0, c1, c2, c3⟩ := continuous_kCoords
  have hXY : {q : kModel (-1) 2 | |(q : KAmb 2).2.2 0| < adsBTZSign b * (q : KAmb 2).1} ∈ 𝓝 v := by
    refine (isOpen_lt c2.abs (continuous_const.mul c0)).mem_nhds ?_
    have hv := (mem_kModel_coord _).1 v.2
    rw [h0, h1] at hv
    refine abs_lt_of_sq_lt_sq ?_ h2.le
    have : (adsBTZSign b * (v : KAmb 2).1) ^ 2 = (v : KAmb 2).1 ^ 2 := by
      linear_combination (v : KAmb 2).1 ^ 2 * adsBTZ_sign_mul_self (adsBTZSign_eq b)
    rw [this]; linarith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hO hXY)
  obtain ⟨ρ, hρ, hch⟩ := hasChords_neg (κ := -1) (by norm_num) v r hr
  refine ⟨Metric.ball v ρ, Metric.ball_mem_nhds v hρ, fun q q' hq hq' h => ?_⟩
  obtain ⟨c, hc, hc0, hc1, hcr, hcR⟩ := hch q q' hq hq' h
  -- the clamped chord
  set d : ℝ → kModel (-1) 2 := fun s => c (projIcc 0 1 zero_le_one s)
  have hdc : Continuous d := hc.comp (continuous_subtype_val.comp continuous_projIcc)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, d s = c s := fun s hs => by simp only [d, projIcc_of_mem _ hs]
  set G : Set (kModel (-1) 2) := {q | |(q : KAmb 2).2.2 1| < (q : KAmb 2).2.1}
  have hG : IsOpen G := isOpen_lt c3.abs c1
  have hdXY : ∀ s, |(d s : KAmb 2).2.2 0| < adsBTZSign b * (d s : KAmb 2).1 := fun s =>
    (hball (hcr _ (projIcc 0 1 zero_le_one s).2)).2
  -- the point of the chord nearest the line
  set e : wedge b := bif b then q' else q
  have hle : ∀ s, (hs : d s ∈ G) →
      ((e : kModel (-1) 2) : KAmb 2).2.1 ^ 2 - ((e : kModel (-1) 2) : KAmb 2).2.2 1 ^ 2 ≤
        (d s : KAmb 2).2.1 ^ 2 - (d s : KAmb 2).2.2 1 ^ 2 := by
    intro s hs
    have hws : d s ∈ wedge b := mem_wedge_iff.2 ⟨hs, hdXY s⟩
    have hI := (projIcc (0 : ℝ) 1 zero_le_one s).2
    set t : ℝ := ((projIcc (0 : ℝ) 1 zero_le_one s : Icc (0 : ℝ) 1) : ℝ)
    have hdt : d s = c t := rfl
    have key : ∀ x y : wedge b, Closer nA nB tc (cls hζ 0 x) (cls hζ 0 y) →
        ((y : kModel (-1) 2) : KAmb 2).2.1 ^ 2 - ((y : kModel (-1) 2) : KAmb 2).2.2 1 ^ 2 ≤
        ((x : kModel (-1) 2) : KAmb 2).2.1 ^ 2 - ((x : kModel (-1) 2) : KAmb 2).2.2 1 ^ 2 := by
      intro x y hxy
      have k1 := (null_cls (φ₁ := 0) hζ x).2.2.2.1
      have k2 := (null_cls (φ₁ := 0) hζ y).2.2.2.1
      have k3 := pow_le_pow_left₀ (tc_nonneg _) hxy.2.2.1 2
      nlinarith
    refine key ⟨d s, hws⟩ e ?_
    cases b
    · rcases hI.1.eq_or_lt with h | h
      · have : (⟨d s, hws⟩ : wedge false) = e := Subtype.ext (by
          show d s = q; rw [hdt, ← h, hc0])
        rw [this]; exact Closer.refl _
      · refine closer_cls hζ _ _ (KLt.kle ?_)
        have := hcR 0 ⟨le_rfl, zero_le_one⟩ t hI h
        rw [hc0] at this; exact this
    · rcases hI.2.eq_or_lt with h | h
      · have : (⟨d s, hws⟩ : wedge true) = e := Subtype.ext (by
          show d s = q'; rw [hdt, h, hc1])
        rw [this]; exact Closer.refl _
      · refine closer_cls hζ _ _ (KLt.kle ?_)
        have := hcR t hI 1 ⟨zero_le_one, le_rfl⟩ h
        rw [hc1] at this; exact this
  have he : 0 < ((e : kModel (-1) 2) : KAmb 2).2.1 ^ 2 - ((e : kModel (-1) 2) : KAmb 2).2.2 1 ^ 2 := by
    obtain ⟨a1, a2⟩ := abs_lt.1 e.2.1
    nlinarith
  have hall : ∀ s, d s ∈ G := by
    have h' : (univ : Set ℝ) ⊆ d ⁻¹' G := by
      refine isPreconnected_univ.subset_of_closure_inter_subset (hG.preimage hdc) ⟨0, trivial, ?_⟩ ?_
      · show d 0 ∈ G
        rw [hd 0 ⟨le_rfl, zero_le_one⟩, hc0]; exact q.2.1
      · rintro s ⟨hs, -⟩
        have hcl1 : IsClosed {s | 0 ≤ (d s : KAmb 2).2.1 ∧
            ((e : kModel (-1) 2) : KAmb 2).2.1 ^ 2 - ((e : kModel (-1) 2) : KAmb 2).2.2 1 ^ 2 ≤
            (d s : KAmb 2).2.1 ^ 2 - (d s : KAmb 2).2.2 1 ^ 2} :=
          (isClosed_le continuous_const (c1.comp hdc)).inter (isClosed_le continuous_const
            (((c1.comp hdc).pow 2).sub ((c3.comp hdc).pow 2)))
        obtain ⟨k1, k2⟩ := closure_minimal (fun s (hs : d s ∈ G) =>
          (⟨((abs_nonneg _).trans_lt hs).le, hle s hs⟩ : _ ∧ _)) hcl1 hs
        exact abs_lt_of_sq_lt_sq (by linarith) k1
    exact fun s => h' trivial
  refine ⟨fun s => ⟨d s, mem_wedge_iff.2 ⟨hall s, hdXY s⟩⟩, hdc.subtype_mk _, Subtype.ext ?_,
    Subtype.ext ?_, fun s _ => (hball (hcr _ (projIcc 0 1 zero_le_one s).2)).1, fun s₁ k₁ s₂ k₂ h12 => ?_⟩
  · show d 0 = q
    rw [hd 0 ⟨le_rfl, zero_le_one⟩, hc0]
  · show d 1 = q'
    rw [hd 1 ⟨zero_le_one, le_rfl⟩, hc1]
  · show KLt (-1) (d s₁ : KAmb 2) (d s₂)
    rw [hd s₁ k₁, hd s₂ k₂]; exact hcR s₁ k₁ s₂ k₂ h12

/-- **Below the line**: a point of the wedge at which both functions are larger than at `y` is
chronologically related to the foot of `y`. -/
theorem klt_foot {y : region φ₁ ζ b} (hy : y ∈ lineIn φ₁ ζ b) {v : kModel (-1) 2}
    (h0 : (v : KAmb 2).2.1 = 0) (h1 : (v : KAmb 2).2.2 1 = 0) (h2 : xc y = adsBTZSign b * (v : KAmb 2).1)
    (h3 : yc y = (v : KAmb 2).2.2 0) (q : wedge b) (hA : nA y < nA (cls hζ φ₁ q))
    (hB : nB y < nB (cls hζ φ₁ q)) :
    Tow b (KLt (-1)) ((q : kModel (-1) 2) : KAmb 2) (v : KAmb 2) := by
  obtain ⟨p1, p2, t1, t2, t3⟩ := null_cls (φ₁ := φ₁) hζ q
  obtain ⟨n1, m1⟩ := region_pos (cls hζ φ₁ q)
  obtain ⟨n1', m1'⟩ := region_pos y
  obtain ⟨e1, e2⟩ := xy_cls (φ₁ := φ₁) hζ q
  have hη := adsBTZ_sign_mul_self (adsBTZSign_eq b)
  have hv := (mem_kModel_coord _).1 v.2
  rw [h0, h1] at hv
  have hmn : (xc y + yc y) * (xc y - yc y) = 1 := by
    rw [h2, h3]; linear_combination hv + (v : KAmb 2).1 ^ 2 * hη
  rw [nA, nA, tc_of_mem hζ hy, div_lt_div_iff₀ n1' n1] at hA
  rw [nB, nB, tc_of_mem hζ hy, div_lt_div_iff₀ m1' m1] at hB
  have hP := polar_lt_one t1.le n1 m1 n1' t3 hmn (by linarith) (by linarith)
  have e : (xc (cls hζ φ₁ q) + yc (cls hζ φ₁ q)) * (xc y - yc y) +
      (xc (cls hζ φ₁ q) - yc (cls hζ φ₁ q)) * (xc y + yc y) =
      2 * kPolar (-1) ((q : kModel (-1) 2) : KAmb 2) (v : KAmb 2) := by
    rw [kPolar_coord, h0, h1, e1, e2, h2, h3]
    linear_combination 2 * ((q : kModel (-1) 2) : KAmb 2).1 * (v : KAmb 2).1 * hη
  have hP0 := add_pos (mul_pos m1 n1') (mul_pos n1 m1')
  have hsq : kPolar (-1) ((q : kModel (-1) 2) : KAmb 2) (v : KAmb 2) ^ 2 < 1 := by nlinarith
  have ht : 0 < ((q : kModel (-1) 2) : KAmb 2).2.1 := (abs_nonneg _).trans_lt q.2.1
  have hx : 0 < adsBTZSign b * (v : KAmb 2).1 := by rw [← h2]; linarith
  cases b
  · refine (klt_neg_iff (by norm_num) v.2 q.1.2).2 ⟨by rw [kPolar_comm]; exact hsq, ?_⟩
    simp only [adsBTZSign, cond_false, one_mul] at hx
    rw [h0, mul_zero, sub_zero]; exact mul_pos hx ht
  · refine (klt_neg_iff (by norm_num) q.1.2 v.2).2 ⟨hsq, ?_⟩
    simp only [adsBTZSign, cond_true] at hx
    rw [h0, mul_zero, zero_sub]; nlinarith

/-- `x ≪_U y`, towards the line. -/
abbrev LtTow (U : Opens (region φ₁ ζ b)) (x y : region φ₁ ζ b) : Prop :=
  Tow b (TransGen (CurveJoin ((str φ₁ hζ b).IsCurve (KLt (-1))) (U : Set _))) x y

/-- **The last piece** of a time-like chain that ends on the line. -/
theorem last_piece {U : Opens (region φ₁ ζ b)} {x y : region φ₁ ζ b} (hy : y ∈ lineIn φ₁ ζ b)
    (h : LtTow hζ U x y) {N : Set (region φ₁ ζ b)} (hN : N ∈ 𝓝 y) :
    ∃ z ∈ N, z ∉ lineIn φ₁ ζ b ∧ LtTow hζ U x z ∧ nA y < nA z ∧ nB y < nB z := by
  -- the last curve, run towards the line
  obtain ⟨γ, hγ, hγU, hγ1, hpre⟩ : ∃ γ, (str φ₁ hζ b).IsCurve (KLt (-1)) γ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ (rev b 1) = y ∧ ∀ z, Tow b (CurveJoin
        ((str φ₁ hζ b).IsCurve (KLt (-1))) (U : Set (region φ₁ ζ b))) (γ (rev b 0)) z → LtTow hζ U x z := by
    cases b
    · obtain ⟨w, ⟨γ, hγ, hγU, h0, h1⟩, hw⟩ := TransGen.head'_iff.1 h
      refine ⟨γ, hγ, hγU, by simpa [rev] using h0, fun z hz => ?_⟩
      simp only [rev, cond_false, sub_zero, h1] at hz
      exact TransGen.head' hz hw
    · obtain ⟨w, hw, γ, hγ, hγU, h0, h1⟩ := TransGen.tail'_iff.1 h
      refine ⟨γ, hγ, hγU, by simpa [rev] using h1, fun z hz => ?_⟩
      simp only [rev, cond_true, h0] at hz
      exact TransGen.tail' hw hz
  have hle : (str φ₁ hζ b).IsCurve (KLe (-1)) γ := hγ.mono fun _ _ => KLt.kle
  have hsub : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ 1 → Tow b (CurveJoin
      ((str φ₁ hζ b).IsCurve (KLt (-1))) (U : Set (region φ₁ ζ b))) (γ (rev b s)) (γ (rev b t)) := by
    intro s t hs hst ht
    cases b
    · refine ⟨fun r => γ ((1 - t) + ((1 - s) - (1 - t)) * r), hγ.comp_affine (by linarith) (by linarith)
        (by linarith), fun r hr => hγU _ (affine_mem_Icc (by linarith) (by linarith) (by linarith) hr),
        by simp [rev], by simp [rev]⟩
    · exact ⟨fun r => γ (s + (t - s) * r), hγ.comp_affine hs hst ht,
        fun r hr => hγU _ (affine_mem_Icc hs hst ht hr), by simp [rev], by simp [rev]⟩
  -- no parameter before the end is on the line
  have hoff : ∀ s, 0 ≤ s → s < 1 → γ (rev b s) ∉ lineIn φ₁ ζ b := by
    intro s hs hs1 hsl
    refine lt_false_of_mem_line hζ hsl (U := U) (x := y) ?_
    have := hsub hs hs1 le_rfl
    rw [hγ1] at this
    cases b
    · exact TransGen.single this
    · exact TransGen.single this
  have hcont : ContinuousWithinAt (γ ∘ rev b) (Icc 0 1) 1 :=
    (hγ.1.comp (continuous_rev b).continuousOn fun s hs => rev_mem hs) 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.1 (hcont (by
    show N ∈ 𝓝 (γ (rev b 1)); rw [hγ1]; exact hN))
  set t := max (1 - ε / 2) (1 / 2) with ht
  have ht1 : t < 1 := max_lt (by linarith) (by norm_num)
  have ht0 : 0 < t := lt_max_of_lt_right (by norm_num)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have htN : γ (rev b t) ∈ N := hεN ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have := le_max_left (1 - ε / 2) (1 / 2)
    constructor <;> linarith, htI⟩
  -- strictly nearer just after `t`
  obtain ⟨ε', hε', w, hw⟩ := exists_lift hζ (isKInvariant_klt (-1)) hγ.1 (rev_mem htI)
    (hoff t ht0.le ht1) (hγ.2.1 _ (rev_mem htI) (by rw [sing_str]; exact hoff t ht0.le ht1))
  set t' := min 1 (t + ε' / 2)
  have htt' : t < t' := lt_min ht1 (by linarith)
  have ht'1 : t' ≤ 1 := min_le_left _ _
  have ht'2 : t' ≤ t + ε' / 2 := min_le_right _ _
  have hwin : ∀ s, t ≤ s → s ≤ t' → rev b s ∈ parWin (rev b t) ε' := by
    intro s h1 h2
    refine ⟨?_, rev_mem ⟨ht0.le.trans h1, h2.trans ht'1⟩⟩
    cases b
    · constructor <;> simp only [rev, cond_false] <;> linarith
    · constructor <;> simp only [rev, cond_true] <;> linarith
  have w1 := hw _ (hwin t le_rfl htt'.le)
  have w2 := hw _ (hwin t' htt'.le le_rfl)
  have hs := strict_cls (φ₁ := φ₁) hζ (w (rev b t)) (w (rev b t')) (by
    cases b
    · exact w2.2 _ (hwin t le_rfl htt'.le) (by simp only [rev, cond_false]; linarith)
    · exact w1.2 _ (hwin t' htt'.le le_rfl) (by simpa only [rev, cond_true]))
  rw [w1.1, w2.1] at hs
  have hc := closer_of_isCurve hζ hle (ht0.le.trans htt'.le) ht'1 le_rfl
  rw [hγ1] at hc
  exact ⟨_, htN, hoff t ht0.le ht1, hpre _ (hsub le_rfl ht0 ht1.le), hc.1.trans_lt hs.1,
    hc.2.1.trans_lt hs.2⟩

theorem LtTow.trans {U : Opens (region φ₁ ζ b)} {x y z : region φ₁ ζ b} (k1 : LtTow hζ U x y)
    (k2 : LtTow hζ U y z) : LtTow hζ U x z := by
  cases b
  · exact TransGen.trans k2 k1
  · exact TransGen.trans k1 k2

/-- **Near its foot, what is before `y` in the quadric is before every point near `y`**, inside `U`. -/
theorem ltTow_foot {U : Opens (region φ₁ ζ b)} {y : region φ₁ ζ b} (hyU : y ∈ U)
    {v : kModel (-1) 2} (hv : IsFoot hζ y v) : ∃ O ∈ 𝓝 v, ∀ q : wedge b, (q : kModel (-1) 2) ∈ O →
      Tow b (KLt (-1)) ((q : kModel (-1) 2) : KAmb 2) (v : KAmb 2) →
      ∀ᶠ y' in 𝓝 y, LtTow hζ U (cls hζ φ₁ q) y' := by
  obtain ⟨h0, h1, h2, h3, hnear, hcls⟩ := hv
  have hvpos : 0 < adsBTZSign b * (v : KAmb 2).1 := by
    obtain ⟨a1, a2⟩ := region_pos y
    rw [← h2]; linarith
  obtain ⟨O₀, hO₀, hO₀U⟩ := hcls U (U.isOpen.mem_nhds hyU)
  obtain ⟨O₁, hO₁, hchord⟩ := exists_chord hζ h0 h1 hvpos hO₀
  have hjoin : ∀ q q' : wedge b, (q : kModel (-1) 2) ∈ O₁ → (q' : kModel (-1) 2) ∈ O₁ →
      Tow b (KLt (-1)) ((q : kModel (-1) 2) : KAmb 2) ((q' : kModel (-1) 2) : KAmb 2) →
      LtTow hζ U (cls hζ φ₁ q) (cls hζ φ₁ q') := by
    have key : ∀ q q' : wedge b, (q : kModel (-1) 2) ∈ O₁ → (q' : kModel (-1) 2) ∈ O₁ →
        KLt (-1) ((q : kModel (-1) 2) : KAmb 2) ((q' : kModel (-1) 2) : KAmb 2) →
        TransGen (CurveJoin ((str φ₁ hζ b).IsCurve (KLt (-1))) (U : Set _))
          (cls hζ φ₁ q) (cls hζ φ₁ q') := by
      intro q q' hq hq' hk
      obtain ⟨w, hw, w0, w1, hwO, hwK⟩ := hchord q q' hq hq' hk
      exact TransGen.single ⟨_, isCurve_cls hζ hw.continuousOn hwK, fun s hs => hO₀U _ (hwO s hs),
        by rw [w0], by rw [w1]⟩
    intro q q' hq hq' hk
    cases b
    · exact key q' q hq' hq hk
    · exact key q q' hq hq' hk
  refine ⟨O₁, hO₁, fun q hq hqv => ?_⟩
  have hO₂ : O₁ ∩ {q' : kModel (-1) 2 | Tow b (KLt (-1)) ((q : kModel (-1) 2) : KAmb 2) (q' : KAmb 2)} ∈
      𝓝 v := by
    refine inter_mem hO₁ (IsOpen.mem_nhds ?_ hqv)
    cases b
    · exact (isOpen_klt_left (-1) _).preimage continuous_subtype_val
    · exact (isOpen_klt_right (-1) _).preimage continuous_subtype_val
  have hN₂ := hnear _ hO₂
  have hoff : ∀ y', (y' ∉ lineIn φ₁ ζ b → ∃ q' : wedge b, (q' : kModel (-1) 2) ∈ O₁ ∩ {q' |
      Tow b (KLt (-1)) ((q : kModel (-1) 2) : KAmb 2) (q' : KAmb 2)} ∧ cls hζ φ₁ q' = y') →
      y' ∉ lineIn φ₁ ζ b → LtTow hζ U (cls hζ φ₁ q) y' := by
    intro y' h' hl
    obtain ⟨q', ⟨k1, k2⟩, rfl⟩ := h' hl
    exact hjoin q q' hq k1 k2
  filter_upwards [hN₂.eventually_nhds, U.isOpen.mem_nhds hyU] with y' hy' hy'U
  by_cases hl : y' ∈ lineIn φ₁ ζ b
  swap
  · exact hoff y' hy'.self_of_nhds hl
  -- `y'` on the line: a point just before it
  obtain ⟨z, hz, hzy⟩ : ∃ z, (z ∉ lineIn φ₁ ζ b → ∃ q' : wedge b, (q' : kModel (-1) 2) ∈ O₁ ∩ {q' |
      Tow b (KLt (-1)) ((q : kModel (-1) 2) : KAmb 2) (q' : KAmb 2)} ∧ cls hζ φ₁ q' = z) ∧
      LtTow hζ U z y' := by
    have hNU := inter_mem hy' (U.isOpen.mem_nhds hy'U)
    obtain ⟨L, _, K, Δ, φ, hxφ, -, -, -, ε₀, hε₀, -, hb, hall⟩ :=
      (hasLineType_lineIn hζ hl).bbsprop_classising
    obtain ⟨ε, hε, hεε, hsub⟩ := hb _ hNU
    obtain ⟨-, -, -, -, hF, hP, -⟩ := hall ε hε hεε
    cases b
    · obtain ⟨z, γ, hγ, hγU, g0, g1⟩ := (hP (Or.inl rfl)).2.nonempty
      exact ⟨z, (hsub (g1 ▸ hγU 1 ⟨zero_le_one, le_rfl⟩)).1,
        TransGen.single ⟨γ, hγ, fun s hs => (hsub (hγU s hs)).2, g0, g1⟩⟩
    · obtain ⟨z, γ, hγ, hγU, g0, g1⟩ := (hF (Or.inl rfl)).2.nonempty
      exact ⟨z, (hsub (g0 ▸ hγU 0 ⟨le_rfl, zero_le_one⟩)).1,
        TransGen.single ⟨γ, hγ, fun s hs => (hsub (hγU s hs)).2, g0, g1⟩⟩
  exact LtTow.trans hζ (hoff z hz fun hzl => lt_false_of_mem_line hζ hzl hzy) hzy

/-- **Openness at the points of the line**, on their side. -/
theorem mem_nhds_of_line {U : Opens (region φ₁ ζ b)} {x y : region φ₁ ζ b} (hy : y ∈ lineIn φ₁ ζ b)
    (h : LtTow hζ U x y) : {y' | LtTow hζ U x y'} ∈ 𝓝 y := by
  have hyU : y ∈ U := by
    cases b
    · exact transGen_curveJoin_mem_left h
    · exact transGen_curveJoin_mem_right h
  obtain ⟨v, hv⟩ := exists_foot hζ hy
  obtain ⟨O, hO, hOy⟩ := ltTow_foot hζ hyU hv
  obtain ⟨h0, h1, h2, h3, hnear, -⟩ := hv
  obtain ⟨z, hz, hzl, hxz, hA, hB⟩ := last_piece hζ hy h (hnear O hO)
  obtain ⟨q, hq, rfl⟩ := hz hzl
  exact (hOy q hq (klt_foot hζ hy h0 h1 h2 h3 q hA hB)).mono fun y' h' => LtTow.trans hζ hxz h'

variable (φ₁ b)

/-- **The Causality of the region**: its relations of record have open `I^±_U(x)`. -/
def causality : Causal.Causality (region φ₁ ζ b) :=
  curveCausality ((str φ₁ hζ b).IsCurve (KLe (-1))) ((str φ₁ hζ b).IsCurve (KLt (-1)))
    (str φ₁ hζ b).isCurve_const (fun _ hγ => hγ.mono fun _ _ => KLt.kle)
    (fun U x => isOpen_iff_mem_nhds.2 fun y hy => by
      by_cases hl : y ∈ lineIn φ₁ ζ b
      · cases b
        · exact (lt_false_of_mem_line hζ hl hy).elim
        · exact mem_nhds_of_line hζ (b := true) hl hy
      · exact SingularChartStructure.lt_right_mem_nhds (hasChords_of_nonpos (by norm_num)) hy
          (by rwa [sing_str]))
    (fun U x => isOpen_iff_mem_nhds.2 fun y hy => by
      by_cases hl : y ∈ lineIn φ₁ ζ b
      · cases b
        · exact mem_nhds_of_line hζ (b := false) hl hy
        · exact (lt_false_of_mem_line hζ hl hy).elim
      · exact SingularChartStructure.lt_left_mem_nhds (hasChords_of_nonpos (by norm_num)) hy
          (by rwa [sing_str]))
    (str φ₁ hζ b).precausality_glues

theorem causality_toPrecausality :
    (causality φ₁ hζ b).toPrecausality = (str φ₁ hζ b).precausality := rfl

end Open

/-! ## 8. The coordinates of the region, `D² × ]−1, 1[` -/

section Coordinates

variable {φ₁ : ℝ} {ζ : ℝ} (hζ : 0 < ζ) {b : Bool}

theorem one_sub_tc_sq (z : region φ₁ ζ b) (hz : 0 ≤ 1 - xc z ^ 2 + yc z ^ 2) :
    (xc z + yc z) * (xc z - yc z) = 1 - tc z ^ 2 := by
  rw [tc, Real.sq_sqrt hz]; ring

/-- `ℬ ≃ₜ 𝕊² × ℝ` in the coordinates: the height is `−x₀/√(1 + y₁²)`, the abscissa `y₁`. -/
theorem spaceHomeo_coords (z : AdSBTZSpace φ₁ ζ) :
    ((adsBTZSpaceHomeo φ₁ hζ z).1 : Euc3).fst = -AdSBTZSpace.x₀ φ₁ ζ z / √(1 + AdSBTZSpace.y₁ φ₁ ζ z ^ 2) ∧
      (adsBTZSpaceHomeo φ₁ hζ z).2 = AdSBTZSpace.y₁ φ₁ ζ z := by
  obtain ⟨p, rfl⟩ := AdSBTZSpace.mk_surjective φ₁ ζ z
  rw [adsBTZSpaceHomeo_mk]
  exact ⟨rfl, rfl⟩

/-- The coordinate in the disc: `τ` times the angle. -/
def zc (z : region φ₁ ζ b) : ℂ := √(1 + yc z ^ 2) • ((adsBTZSpaceHomeo φ₁ hζ z).1 : Euc3).snd

theorem continuous_zc : Continuous (zc hζ : region φ₁ ζ b → ℂ) := by
  have h1 : Continuous fun z : region φ₁ ζ b => ((adsBTZSpaceHomeo φ₁ hζ z).1 : Euc3).snd :=
    (WithLp.continuous_snd 2 ℝ ℂ).comp (continuous_subtype_val.comp (continuous_fst.comp
      ((adsBTZSpaceHomeo φ₁ hζ).continuous.comp continuous_subtype_val)))
  exact ((continuous_const.add (continuous_yc.pow 2)).sqrt).smul h1

include hζ in
theorem tc_arg_nonneg (z : region φ₁ ζ b) : 0 ≤ 1 - xc z ^ 2 + yc z ^ 2 := by
  obtain ⟨h1, -⟩ := spaceHomeo_coords hζ (z : AdSBTZSpace φ₁ ζ)
  have hn := norm_polarSum_sq ((adsBTZSpaceHomeo φ₁ hζ z).1 : Euc3)
  rw [norm_raySphere, h1, div_pow, Real.sq_sqrt (by positivity), neg_sq] at hn
  have h2 : 0 < 1 + AdSBTZSpace.y₁ φ₁ ζ z ^ 2 := by positivity
  have h3 : AdSBTZSpace.x₀ φ₁ ζ z ^ 2 ≤ 1 + AdSBTZSpace.y₁ φ₁ ζ z ^ 2 := by
    rw [← div_le_one h2]; nlinarith [sq_nonneg ‖((adsBTZSpaceHomeo φ₁ hζ z).1 : Euc3).snd‖]
  have h4 : xc z ^ 2 = AdSBTZSpace.x₀ φ₁ ζ z ^ 2 := by
    rw [xc]; linear_combination AdSBTZSpace.x₀ φ₁ ζ z ^ 2 * adsBTZ_sign_mul_self (adsBTZSign_eq b)
  rw [h4, yc]; linarith

theorem norm_zc (z : region φ₁ ζ b) : ‖zc hζ z‖ = tc z := by
  obtain ⟨h1, -⟩ := spaceHomeo_coords hζ (z : AdSBTZSpace φ₁ ζ)
  have hn := norm_polarSum_sq ((adsBTZSpaceHomeo φ₁ hζ z).1 : Euc3)
  rw [norm_raySphere, h1, div_pow, Real.sq_sqrt (by positivity), neg_sq] at hn
  have h2 : 0 < 1 + AdSBTZSpace.y₁ φ₁ ζ z ^ 2 := by positivity
  have h4 : xc z ^ 2 = AdSBTZSpace.x₀ φ₁ ζ z ^ 2 := by
    rw [xc]; linear_combination AdSBTZSpace.x₀ φ₁ ζ z ^ 2 * adsBTZ_sign_mul_self (adsBTZSign_eq b)
  refine (pow_left_inj₀ (norm_nonneg _) (tc_nonneg z) two_ne_zero).1 ?_
  rw [tc, Real.sq_sqrt (tc_arg_nonneg hζ z), zc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), h4]
  have h5 : ‖((adsBTZSpaceHomeo φ₁ hζ z).1 : Euc3).snd‖ ^ 2 =
      1 - AdSBTZSpace.x₀ φ₁ ζ z ^ 2 / (1 + AdSBTZSpace.y₁ φ₁ ζ z ^ 2) := by linarith
  rw [h5, yc]
  field_simp
  ring

include hζ in
theorem tc_lt_one (z : region φ₁ ζ b) : tc z < 1 := by
  obtain ⟨h1, h2⟩ := region_pos z
  have := one_sub_tc_sq z (tc_arg_nonneg hζ z)
  nlinarith [mul_pos h2 h1, tc_nonneg z]

theorem ratio_mem (z : region φ₁ ζ b) : yc z / xc z ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := region_pos z
  have h3 : 0 < xc z := by linarith
  exact ⟨by rw [lt_div_iff₀ h3]; linarith, by rw [div_lt_one h3]; linarith⟩

/-- `η x₀` in terms of the coordinates. -/
def xOf (p : Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1) : ℝ := √(1 - ‖(p.1 : ℂ)‖ ^ 2) / √(1 - (p.2 : ℝ) ^ 2)

/-- `y₁` in terms of the coordinates. -/
def yOf (p : Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1) : ℝ := p.2 * xOf p

theorem xOf_spec (p : Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1) :
    0 < xOf p ∧ xOf p ^ 2 - yOf p ^ 2 = 1 - ‖(p.1 : ℂ)‖ ^ 2 := by
  have h1 : 0 < 1 - ‖(p.1 : ℂ)‖ ^ 2 := by
    have := mem_ball_zero_iff.1 p.1.2; nlinarith [norm_nonneg (p.1 : ℂ)]
  have h2 : 0 < 1 - (p.2 : ℝ) ^ 2 := by nlinarith [p.2.2.1, p.2.2.2]
  refine ⟨div_pos (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 h2), ?_⟩
  rw [yOf, mul_pow, xOf, div_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  field_simp

theorem continuous_xOf : Continuous xOf := by
  unfold xOf
  refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
  exact (Real.sqrt_pos.2 (by nlinarith [p.2.2.1, p.2.2.2])).ne'

theorem continuous_yOf : Continuous yOf :=
  (continuous_subtype_val.comp continuous_snd).mul continuous_xOf

/-- The point of `𝕊² × ℝ` of given coordinates. -/
def spherePt (b : Bool) (p : Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1) : Sph2 × ℝ :=
  (⟨WithLp.toLp 2 (-(adsBTZSign b * xOf p) / √(1 + yOf p ^ 2), (√(1 + yOf p ^ 2))⁻¹ • (p.1 : ℂ)), by
    refine mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_)
    have h := (xOf_spec p).2
    have hη := adsBTZ_sign_mul_self (adsBTZSign_eq b)
    rw [norm_toLp_sq, norm_smul, mul_pow, div_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity), neg_sq, mul_pow, pow_two (adsBTZSign b), hη]
    field_simp
    linarith⟩, yOf p)

theorem continuous_spherePt (b : Bool) : Continuous (spherePt b) := by
  have h : Continuous fun p => √(1 + yOf p ^ 2) := (continuous_const.add (continuous_yOf.pow 2)).sqrt
  have h0 : ∀ p, √(1 + yOf p ^ 2) ≠ 0 := fun p => (adsBTZ_sqrt_pos _).ne'
  refine (Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 ℝ ℂ).comp ?_) _).prodMk continuous_yOf
  exact ((continuous_const.mul continuous_xOf).neg.div h h0).prodMk
    ((h.inv₀ h0).smul (continuous_subtype_val.comp continuous_fst))

theorem symm_spherePt (p : Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1) :
    AdSBTZSpace.x₀ φ₁ ζ ((adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p)) = adsBTZSign b * xOf p ∧
      AdSBTZSpace.y₁ φ₁ ζ ((adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p)) = yOf p := by
  obtain ⟨h1, h2⟩ := spaceHomeo_coords hζ ((adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p))
  rw [Homeomorph.apply_symm_apply] at h1 h2
  have h2' : AdSBTZSpace.y₁ φ₁ ζ ((adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p)) = yOf p := h2.symm
  refine ⟨?_, h2'⟩
  rw [h2'] at h1
  have h3 : -(adsBTZSign b * xOf p) / √(1 + yOf p ^ 2) = _ := h1
  rw [div_left_inj' (adsBTZ_sqrt_pos _).ne'] at h3
  linarith

/-- The coordinates of a point of the region. -/
def coords (z : region φ₁ ζ b) : Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1 :=
  (⟨zc hζ z, by rw [mem_ball_zero_iff, norm_zc]; exact tc_lt_one hζ z⟩, ⟨yc z / xc z, ratio_mem z⟩)

/-- The coordinates determine `η x₀` and `y₁`. -/
theorem xOf_coords (z : region φ₁ ζ b) : xOf (coords hζ z) = xc z ∧ yOf (coords hζ z) = yc z := by
  obtain ⟨h1, h2⟩ := region_pos z
  have hx : 0 < xc z := by linarith
  have h4 : yOf (coords hζ z) = yc z / xc z * xOf (coords hζ z) := rfl
  have e1 : xOf (coords hζ z) = xc z := by
    refine (pow_left_inj₀ (xOf_spec _).1.le hx.le two_ne_zero).1 ?_
    have h := (xOf_spec (coords hζ z)).2
    have h3 : ‖((coords hζ z).1 : ℂ)‖ = tc z := norm_zc hζ z
    rw [h3, h4, ← one_sub_tc_sq z (tc_arg_nonneg hζ z)] at h
    have h5 : xc z ^ 2 - yc z ^ 2 ≠ 0 := by
      have := mul_pos h2 h1
      intro h0; nlinarith
    have h6 : (xc z ^ 2 - yc z ^ 2) * (xOf (coords hζ z) ^ 2 - xc z ^ 2) = 0 := by
      field_simp at h; linear_combination h
    have := (mul_eq_zero.1 h6).resolve_left h5
    linarith
  exact ⟨e1, by rw [h4, e1, div_mul_cancel₀ _ hx.ne']⟩

/-- The point of the region of given coordinates. -/
def ofCoords (p : Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1) : region φ₁ ζ b :=
  ⟨(adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p), by
    obtain ⟨h1, h2⟩ := symm_spherePt (φ₁ := φ₁) hζ (b := b) p
    have hx : |yOf p| < xOf p := by
      rw [yOf, abs_mul, abs_of_pos (xOf_spec p).1]
      exact mul_lt_of_lt_one_left (xOf_spec p).1 (abs_lt.2 p.2.2)
    have e : adsBTZSign b * (adsBTZSign b * xOf p) = xOf p := by
      rw [← mul_assoc, adsBTZ_sign_mul_self (adsBTZSign_eq b), one_mul]
    refine ⟨?_, ?_⟩
    · rw [h1, h2, e]; exact hx
    · rw [h1, h2, e, one_mul, one_mul]; exact (le_abs_self _).trans_lt hx⟩

/-- **The region is `D² × ]−1, 1[`**, by `(τ e^{2iπφ/ζ}, y₁/(η x₀))`: the line is `{0} × ]−1, 1[`. -/
def regionHomeo : region φ₁ ζ b ≃ₜ Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1 where
  toFun := coords hζ
  invFun := ofCoords hζ
  left_inv z := by
    refine Subtype.ext ((Homeomorph.symm_apply_eq _).2 ?_)
    have hη := adsBTZ_sign_mul_self (adsBTZSign_eq b)
    obtain ⟨e1, e2⟩ := xOf_coords hζ z
    obtain ⟨k1, k2⟩ := spaceHomeo_coords hζ (z : AdSBTZSpace φ₁ ζ)
    refine Prod.ext (Subtype.ext ((WithLp.ofLp_injective 2) (Prod.ext ?_ ?_))) (e2.trans k2.symm)
    · refine Eq.trans ?_ k1.symm
      show -(adsBTZSign b * xOf (coords hζ z)) / √(1 + yOf (coords hζ z) ^ 2) = _
      rw [e1, e2, xc, ← mul_assoc, hη, one_mul]; rfl
    · show (√(1 + yOf (coords hζ z) ^ 2))⁻¹ • zc hζ z = _
      rw [e2, zc, smul_smul, inv_mul_cancel₀ (adsBTZ_sqrt_pos _).ne', one_smul]
      rfl
  right_inv p := by
    obtain ⟨h1, h2⟩ := symm_spherePt (φ₁ := φ₁) hζ (b := b) p
    have hη := adsBTZ_sign_mul_self (adsBTZSign_eq b)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show √(1 + AdSBTZSpace.y₁ φ₁ ζ ((adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p)) ^ 2) •
        ((adsBTZSpaceHomeo φ₁ hζ ((adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p))).1 : Euc3).snd = p.1
      rw [h2, Homeomorph.apply_symm_apply]
      show √(1 + yOf p ^ 2) • (√(1 + yOf p ^ 2))⁻¹ • (p.1 : ℂ) = p.1
      rw [smul_smul, mul_inv_cancel₀ (adsBTZ_sqrt_pos _).ne', one_smul]
    · show AdSBTZSpace.y₁ φ₁ ζ ((adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p)) /
        (adsBTZSign b * AdSBTZSpace.x₀ φ₁ ζ ((adsBTZSpaceHomeo φ₁ hζ).symm (spherePt b p))) = p.2
      rw [h1, h2, ← mul_assoc, hη, one_mul, yOf, mul_div_assoc, div_self (xOf_spec p).1.ne', mul_one]
  continuous_toFun := ((continuous_zc hζ).subtype_mk _).prodMk
    ((continuous_yc.div continuous_xc fun z => by
      obtain ⟨h1, h2⟩ := region_pos z; intro h; linarith).subtype_mk _)
  continuous_invFun := ((adsBTZSpaceHomeo φ₁ hζ).symm.continuous.comp (continuous_spherePt b)).subtype_mk _

theorem regionHomeo_apply (z : region φ₁ ζ b) :
    ((regionHomeo hζ z).1 : ℂ) = zc hζ z ∧ ((regionHomeo hζ z).2 : ℝ) = yc z / xc z := ⟨rfl, rfl⟩

/-- **The region is homeomorphic to `ℂ × ℝ`.** -/
def regionHomeoPlane : region φ₁ ζ b ≃ₜ ℂ × ℝ :=
  (regionHomeo hζ).trans (Homeomorph.unitBall.symm.prodCongr adsBTZIooHomeo)

end Coordinates

/-! ## 9. The slices through the line -/

section Slice

variable {φ₁ : ℝ} {ζ : ℝ} (hζ : 0 < ζ) {b : Bool}

variable (φ₁ ζ b) in
/-- **The slice `S_K`**, `K > 0`: `(1 + τ)⁴ = K (η x₀ − y₁)(η x₀ + y₁)³`; in the coordinates
`τ = tanh h`, `y₁/(η x₀) = tanh σ` it is `σ = 2h + s`, `K = e^{−2s}`. -/
def slice (K : ℝ) : Set (region φ₁ ζ b) := {z | nA z * nB z ^ 3 = K}

theorem isClosed_slice (K : ℝ) : IsClosed (slice φ₁ ζ b K) :=
  isClosed_eq (continuous_nA.mul (continuous_nB.pow 3)) continuous_const

theorem Closer.eq_of_slice {z z' : region φ₁ ζ b} (h : Closer nA nB tc z z')
    (he : nA z * nB z ^ 3 = nA z' * nB z' ^ 3) : z' = z := by
  obtain ⟨h1, h2, -, h4⟩ := h
  have a := nA_pos z
  have b := nB_pos z
  have a' := nA_pos z'
  have b' := nB_pos z'
  have c1 : nB z' ^ 3 ≤ nB z ^ 3 := pow_le_pow_left₀ b'.le h2 3
  have b3 := pow_pos b 3
  have b3' := pow_pos b' 3
  have e1 : nA z' = nA z := by nlinarith
  have e2 : nB z' ^ 3 = nB z ^ 3 := by rw [e1] at he; exact (mul_left_cancel₀ a.ne' he).symm
  exact h4 e1 ((pow_left_inj₀ b'.le b.le three_ne_zero).1 e2)

/-- **The slice is acausal**: no causal curve joins two of its points. -/
theorem isAcausal_slice (K : ℝ) : (str φ₁ hζ b).IsAcausal (slice φ₁ ζ b K) := by
  rintro γ hγ - h0 h1 ⟨s, hs, hne⟩
  have hs' := rev_mem (b := b) hs
  have k1 := closer_of_isCurve hζ hγ le_rfl hs'.1 hs'.2
  have k2 := closer_of_isCurve hζ hγ hs'.1 hs'.2 le_rfl
  rw [rev_rev] at k1 k2
  obtain ⟨m0, m1⟩ : γ (rev b 0) ∈ slice φ₁ ζ b K ∧ γ (rev b 1) ∈ slice φ₁ ζ b K := by
    cases b
    · simpa [rev] using And.intro h1 h0
    · simpa [rev] using And.intro h0 h1
  have e := Closer.eq_of_slice (k1.trans k2) (m0.trans m1.symm)
  rw [e] at k2
  have e' : γ s = γ (rev b 0) := by
    obtain ⟨a1, a2, -, a4⟩ := k1
    exact a4 (le_antisymm a1 k2.1) (le_antisymm a2 k2.2.1)
  have e0 : γ 0 = γ (rev b 0) := by
    cases b
    · simpa [rev] using e
    · simp [rev]
  exact hne (e'.trans e0.symm)

/-- The slice is acausal for the relation `≤` of the region. -/
theorem eq_of_le_slice {K : ℝ} {x y : region φ₁ ζ b} (hx : x ∈ slice φ₁ ζ b K)
    (hy : y ∈ slice φ₁ ζ b K) {U : Opens (region φ₁ ζ b)}
    (h : (str φ₁ hζ b).precausality.le U x y) : x = y := by
  have k := closer_of_le hζ h
  cases b
  · exact Closer.eq_of_slice k (hy.trans hx.symm)
  · exact (Closer.eq_of_slice k (hx.trans hy.symm)).symm

/-- **The slice is edgeless.** -/
theorem isEdgeless_slice (K : ℝ) : (str φ₁ hζ b).IsEdgeless (slice φ₁ ζ b K) := by
  refine ⟨((isAcausal_slice hζ K).isLocallyAcausal).isLocallyAchronal, fun x hx => ?_⟩
  refine ⟨univ, univ_mem, fun γ hγ _ h0 h1 => ?_⟩
  obtain ⟨γ₀, hγ₀, -, a0, a1⟩ := h0
  obtain ⟨γ₁, hγ₁, -, b0, b1⟩ := h1
  have k0 := closer_of_isCurve hζ (hγ₀.mono fun _ _ => KLt.kle) le_rfl zero_le_one le_rfl
  have k1 := closer_of_isCurve hζ (hγ₁.mono fun _ _ => KLt.kle) le_rfl zero_le_one le_rfl
  have hF : ContinuousOn (fun s => nA (γ s) * nB (γ s) ^ 3) (Icc 0 1) :=
    (continuous_nA.mul (continuous_nB.pow 3)).comp_continuousOn hγ.1
  have key : ∀ {z z' : region φ₁ ζ b}, Closer nA nB tc z z' →
      nA z' * nB z' ^ 3 ≤ nA z * nB z ^ 3 := fun {z z'} h =>
    mul_le_mul h.1 (pow_le_pow_left₀ (nB_pos z').le h.2.1 3) (pow_pos (nB_pos z') 3).le (nA_pos z).le
  have hK : nA x * nB x ^ 3 = K := hx
  cases b
  · have c0 := key k0
    have c1 := key k1
    simp only [rev, cond_false, sub_zero, sub_self, a0, a1, b0, b1, hK] at c0 c1
    obtain ⟨s, hs, h⟩ := intermediate_value_Icc zero_le_one hF ⟨c0, c1⟩
    exact ⟨s, hs, h⟩
  · have c0 := key k0
    have c1 := key k1
    simp only [rev, cond_true, a0, a1, b0, b1, hK] at c0 c1
    obtain ⟨s, hs, h⟩ := intermediate_value_Icc' zero_le_one hF ⟨c1, c0⟩
    exact ⟨s, hs, h⟩

/-- The slice as a graph over the disc. -/
def graphFn (K T : ℝ) : ℝ := ((1 + T) ^ 2 - K * (1 - T) ^ 2) / ((1 + T) ^ 2 + K * (1 - T) ^ 2)

theorem graphFn_mem {K : ℝ} (hK : 0 < K) {T : ℝ} (h0 : 0 ≤ T) (h1 : T < 1) :
    graphFn K T ∈ Ioo (-1 : ℝ) 1 := by
  have a : 0 < (1 + T) ^ 2 := by positivity
  have b : 0 < K * (1 - T) ^ 2 := mul_pos hK (pow_pos (by linarith) 2)
  exact ⟨by rw [graphFn, lt_div_iff₀ (by linarith)]; linarith,
    by rw [graphFn, div_lt_one (by linarith)]; linarith⟩

include hζ in
theorem mem_slice_iff {K : ℝ} (hK : 0 < K) (z : region φ₁ ζ b) :
    z ∈ slice φ₁ ζ b K ↔ yc z / xc z = graphFn K (tc z) := by
  obtain ⟨n1, m1⟩ := region_pos z
  have h := one_sub_tc_sq z (tc_arg_nonneg hζ z)
  have hT0 := tc_nonneg z
  have hT1 := tc_lt_one hζ z
  have hx : 0 < xc z := by linarith
  have a : 0 < (1 + tc z) ^ 2 := by positivity
  have b' : 0 < K * (1 - tc z) ^ 2 := mul_pos hK (pow_pos (by linarith) 2)
  rw [slice, mem_setOf_eq, nA, nB, graphFn, div_eq_div_iff hx.ne' (by linarith), div_pow,
    div_mul_div_comm, div_eq_iff (by positivity)]
  set T := tc z
  set X := xc z
  set Y := yc z
  have e1 : Y * ((1 + T) ^ 2 + K * (1 - T) ^ 2) = ((1 + T) ^ 2 - K * (1 - T) ^ 2) * X ↔
      (X + Y) * (K * (1 - T) ^ 2) = (X - Y) * (1 + T) ^ 2 := by
    constructor <;> intro h' <;> linarith
  rw [e1]
  have h1T : 0 < 1 - T := by linarith
  have h2T : 0 < 1 + T := by linarith
  constructor
  · intro h'
    have : (X + Y) * ((X + Y) * (K * (1 - T) ^ 2) - (X - Y) * (1 + T) ^ 2) * (1 + T) = 0 := by
      linear_combination (-(1 - T)) * h' + (-(K * (X + Y) ^ 2 * (1 - T)) - (1 + T) ^ 3) * h
    have := (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h2T.ne')).resolve_left m1.ne'
    linarith
  · intro h'
    have : (1 - T) * ((1 + T) * (1 + T) ^ 3 - K * ((X - Y) * (X + Y) ^ 3)) = 0 := by
      linear_combination (-(X + Y) * (1 + T)) * h' + (-(K * (X + Y) ^ 2 * (1 - T)) - (1 + T) ^ 3) * h
    have := (mul_eq_zero.1 this).resolve_left h1T.ne'
    linarith

/-- The point of the graph over a point of the disc. -/
def graphPt {K : ℝ} (hK : 0 < K) (w : Metric.ball (0 : ℂ) 1) : Metric.ball (0 : ℂ) 1 × Ioo (-1 : ℝ) 1 :=
  (w, ⟨graphFn K ‖(w : ℂ)‖, graphFn_mem hK (norm_nonneg _) (mem_ball_zero_iff.1 w.2)⟩)

theorem symm_graphPt_mem {K : ℝ} (hK : 0 < K) (w : Metric.ball (0 : ℂ) 1) :
    (regionHomeo hζ).symm (graphPt hK w) ∈ slice φ₁ ζ b K := by
  rw [mem_slice_iff hζ hK]
  obtain ⟨h1, h2⟩ := regionHomeo_apply hζ ((regionHomeo (φ₁ := φ₁) (b := b) hζ).symm (graphPt hK w))
  rw [Homeomorph.apply_symm_apply] at h1 h2
  rw [← h2, ← norm_zc hζ, ← h1]
  rfl

/-- **The slice is a disc.** -/
def sliceHomeo {K : ℝ} (hK : 0 < K) : slice φ₁ ζ b K ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun z := (regionHomeo hζ z.1).1
  invFun w := ⟨(regionHomeo hζ).symm (graphPt hK w), symm_graphPt_mem hζ hK w⟩
  left_inv z := by
    refine Subtype.ext ((Homeomorph.symm_apply_eq _).2 (Prod.ext rfl (Subtype.ext ?_)))
    have h := (mem_slice_iff hζ hK z.1).1 z.2
    show graphFn K ‖zc hζ z.1‖ = yc z.1 / xc z.1
    rw [norm_zc, h]
  right_inv w := congrArg Prod.fst (Homeomorph.apply_symm_apply (regionHomeo hζ) (graphPt hK w))
  continuous_toFun := continuous_fst.comp ((regionHomeo hζ).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ((regionHomeo hζ).symm.continuous.comp
      (continuous_id.prodMk (Continuous.subtype_mk ?_ _))) _
    unfold graphFn
    refine Continuous.div (by fun_prop) (by fun_prop) fun w => ?_
    have h1 := mem_ball_zero_iff.1 w.2
    have a : 0 < (1 + ‖(w : ℂ)‖) ^ 2 := by positivity
    have b' : 0 < K * (1 - ‖(w : ℂ)‖) ^ 2 := mul_pos hK (pow_pos (by linarith) 2)
    exact (by linarith : (0 : ℝ) < _).ne'

end Slice

/-! ## 10. The slices are space-like surfaces of record -/

section Smooth

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **The slice in the quadric**, `K = e^{−2s}`: `(h, φ) ↦ (η cosh(2h + s)/cosh h, tanh h cosh φ,
sinh(2h + s)/cosh h, tanh h sinh φ)`. -/
def sliceAmb (η s h φ : ℝ) : KAmb 2 :=
  (η * (Real.cosh (2 * h + s) / Real.cosh h), (Real.sinh h / Real.cosh h * Real.cosh φ,
    (WithLp.toLp 2 ![Real.sinh (2 * h + s) / Real.cosh h, Real.sinh h / Real.cosh h * Real.sinh φ] : ℝ²)))

theorem sliceAmb_coords (η s h φ : ℝ) : (sliceAmb η s h φ).1 = η * (Real.cosh (2 * h + s) / Real.cosh h) ∧
    (sliceAmb η s h φ).2.1 = Real.sinh h / Real.cosh h * Real.cosh φ ∧
    (sliceAmb η s h φ).2.2 0 = Real.sinh (2 * h + s) / Real.cosh h ∧
    (sliceAmb η s h φ).2.2 1 = Real.sinh h / Real.cosh h * Real.sinh φ := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [sliceAmb]

theorem sliceAmb_mem {η : ℝ} (hη : η = 1 ∨ η = -1) (s h φ : ℝ) : sliceAmb η s h φ ∈ kModel (-1) 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := sliceAmb_coords η s h φ
  rw [mem_kModel_coord, h1, h2, h3, h4]
  have hc := (Real.cosh_pos h).ne'
  have k1 := Real.cosh_sq (2 * h + s)
  have k2 := Real.cosh_sq h
  have k3 := Real.cosh_sq φ
  have hηη := adsBTZ_sign_mul_self hη
  have e : (η * (Real.cosh (2 * h + s) / Real.cosh h)) ^ 2 + (Real.sinh h / Real.cosh h * Real.cosh φ) ^ 2 -
      (Real.sinh (2 * h + s) / Real.cosh h) ^ 2 - (Real.sinh h / Real.cosh h * Real.sinh φ) ^ 2 =
      ((η * η) * Real.cosh (2 * h + s) ^ 2 - Real.sinh (2 * h + s) ^ 2 +
        Real.sinh h ^ 2 * (Real.cosh φ ^ 2 - Real.sinh φ ^ 2)) / Real.cosh h ^ 2 := by
    field_simp
    ring
  rw [e, hηη, div_eq_one_iff_eq (pow_ne_zero 2 hc), k1, k3, k2]
  ring

/-- **The tangent vectors of the slice are space-like**: along `(h + r a, φ + r b)` the speed has square
`3 a²/cosh² h + tanh² h b²`. -/
theorem hasDerivAt_sliceAmb {η : ℝ} (hη : η = 1 ∨ η = -1) (s h φ a b : ℝ) :
    ∃ v : KAmb 2, HasDerivAt (fun r : ℝ => sliceAmb η s (h + r * a) (φ + r * b)) v 0 ∧
      kMetric (-1) v = 3 * a ^ 2 / Real.cosh h ^ 2 + (Real.sinh h / Real.cosh h) ^ 2 * b ^ 2 := by
  have hc := (Real.cosh_pos h).ne'
  have l1 : HasDerivAt (fun r : ℝ => h + r * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add h
  have l2 : HasDerivAt (fun r : ℝ => φ + r * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add φ
  have l3 : HasDerivAt (fun r : ℝ => 2 * (h + r * a) + s) (2 * a) 0 := (l1.const_mul 2).add_const s
  have z1 : h + (0 : ℝ) * a = h := by ring
  have z2 : φ + (0 : ℝ) * b = φ := by ring
  have dc : HasDerivAt (fun r : ℝ => Real.cosh (h + r * a)) (Real.sinh h * a) 0 := by
    have := l1.cosh; rwa [z1] at this
  have ds : HasDerivAt (fun r : ℝ => Real.sinh (h + r * a)) (Real.cosh h * a) 0 := by
    have := l1.sinh; rwa [z1] at this
  have dC : HasDerivAt (fun r : ℝ => Real.cosh (2 * (h + r * a) + s)) (Real.sinh (2 * h + s) * (2 * a)) 0 := by
    have := l3.cosh; rwa [z1] at this
  have dS : HasDerivAt (fun r : ℝ => Real.sinh (2 * (h + r * a) + s)) (Real.cosh (2 * h + s) * (2 * a)) 0 := by
    have := l3.sinh; rwa [z1] at this
  have dp : HasDerivAt (fun r : ℝ => Real.cosh (φ + r * b)) (Real.sinh φ * b) 0 := by
    have := l2.cosh; rwa [z2] at this
  have dq : HasDerivAt (fun r : ℝ => Real.sinh (φ + r * b)) (Real.cosh φ * b) 0 := by
    have := l2.sinh; rwa [z2] at this
  have hc0 : Real.cosh (h + (0 : ℝ) * a) ≠ 0 := by rw [z1]; exact hc
  have dt := ds.div dc hc0
  have key := hasDerivAt_kAmb_two ((dC.div dc hc0).const_mul η) (dt.mul dp) (dS.div dc hc0) (dt.mul dq)
  refine ⟨_, key, ?_⟩
  rw [kMetric_coord]
  simp only [z1, z2, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.div_apply]
  have k1 := Real.cosh_sq (2 * h + s)
  have k2 := Real.cosh_sq h
  have k3 := Real.cosh_sq φ
  have hηη := adsBTZ_sign_mul_self hη
  set c := Real.cosh h
  set σ := Real.sinh h
  set C := Real.cosh (2 * h + s)
  set S := Real.sinh (2 * h + s)
  set p := Real.cosh φ
  set q := Real.sinh φ
  have e : -(η * ((S * (2 * a) * c - C * (σ * a)) / c ^ 2)) ^ 2 -
      ((c * a * c - σ * (σ * a)) / c ^ 2 * p + σ / c * (q * b)) ^ 2 +
      ((C * (2 * a) * c - S * (σ * a)) / c ^ 2) ^ 2 +
      ((c * a * c - σ * (σ * a)) / c ^ 2 * q + σ / c * (p * b)) ^ 2 =
      (-(η * η) * (S * (2 * a) * c - C * (σ * a)) ^ 2 + (C * (2 * a) * c - S * (σ * a)) ^ 2 -
        (c * a * c - σ * (σ * a)) ^ 2 * (p ^ 2 - q ^ 2) + σ ^ 2 * c ^ 2 * b ^ 2 * (p ^ 2 - q ^ 2)) /
        c ^ 4 := by
    field_simp
    ring
  rw [e, hηη, k3]
  have e2 : (3 * a ^ 2 / c ^ 2 + (σ / c) ^ 2 * b ^ 2) = (3 * a ^ 2 * c ^ 2 + σ ^ 2 * c ^ 2 * b ^ 2) / c ^ 4 := by
    field_simp
  rw [e2]
  congr 1
  have e3 : c ^ 2 = σ ^ 2 + 1 := k2
  have e4 : C ^ 2 = S ^ 2 + 1 := k1
  linear_combination (4 * a ^ 2 * c ^ 2 - σ ^ 2 * a ^ 2) * e4 +
    (-a ^ 2 * (c ^ 2 - σ ^ 2 + 1) + a ^ 2) * e3

theorem contDiff_sliceAmb (η s : ℝ) : ContDiff ℝ 1 fun u : ℝ² => sliceAmb η s (u 0) (u 1) := by
  have h0 : ContDiff ℝ 1 fun u : ℝ² => u 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ 1 fun u : ℝ² => u 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hc : ∀ u : ℝ², Real.cosh (u 0) ≠ 0 := fun u => (Real.cosh_pos _).ne'
  have hl : ContDiff ℝ 1 fun u : ℝ² => 2 * u 0 + s := (contDiff_const.mul h0).add contDiff_const
  have ht : ContDiff ℝ 1 fun u : ℝ² => Real.sinh (u 0) / Real.cosh (u 0) := h0.sinh.div h0.cosh hc
  refine (contDiff_const.mul (hl.cosh.div h0.cosh hc)).prodMk ((ht.mul h1.cosh).prodMk ?_)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact hl.sinh.div h0.cosh hc
  · exact ht.mul h1.sinh

theorem kMetric_fderiv_sliceAmb {η : ℝ} (hη : η = 1 ∨ η = -1) (s : ℝ) (u v : ℝ²) :
    kMetric (-1) (fderiv ℝ (fun u : ℝ² => sliceAmb η s (u 0) (u 1)) u v) =
      3 * v 0 ^ 2 / Real.cosh (u 0) ^ 2 + (Real.sinh (u 0) / Real.cosh (u 0)) ^ 2 * v 1 ^ 2 := by
  obtain ⟨w, hw, hm⟩ := hasDerivAt_sliceAmb hη s (u 0) (u 1) (v 0) (v 1)
  have hl : HasDerivAt (fun r : ℝ => u + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hd := ((contDiff_sliceAmb η s).differentiable one_ne_zero (u + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hl
  rw [zero_smul, add_zero] at hd
  rw [← hm]
  congr 1
  refine hd.unique (hw.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))
  simp [smul_eq_mul]

variable {φ₁ : ℝ} {ζ : ℝ} (hζ : 0 < ζ) {b : Bool}

/-- The points of the wedge over the slice are the `sliceAmb`. -/
theorem slice_iff_sliceAmb (s : ℝ) (q : wedge b) : cls hζ φ₁ q ∈ slice φ₁ ζ b (Real.exp (-2 * s)) ↔
    ∃ h φ : ℝ, 0 < h ∧ ((q : kModel (-1) 2) : KAmb 2) = sliceAmb (adsBTZSign b) s h φ := by
  obtain ⟨p1, p2, t1, t2, t3⟩ := null_cls (φ₁ := φ₁) hζ q
  obtain ⟨n1, m1⟩ := region_pos (cls hζ φ₁ q)
  obtain ⟨e1, e2⟩ := xy_cls (φ₁ := φ₁) hζ q
  have hT1 := tc_lt_one hζ (cls hζ φ₁ q)
  have hηη := adsBTZ_sign_mul_self (adsBTZSign_eq b)
  rw [slice, mem_setOf_eq, nA, nB, div_pow, div_mul_div_comm, div_eq_iff (by positivity)]
  set z := cls hζ φ₁ q
  set v : KAmb 2 := ((q : kModel (-1) 2) : KAmb 2)
  -- on both sides, `T = tanh h` and `X + Y` are known
  have hexp : ∀ h : ℝ, (1 + Real.sinh h / Real.cosh h) = Real.exp h / Real.cosh h ∧
      1 - (Real.sinh h / Real.cosh h) ^ 2 = 1 / Real.cosh h ^ 2 := by
    intro h
    have hc := (Real.cosh_pos h).ne'
    constructor
    · rw [← Real.cosh_add_sinh]; field_simp
    · have := Real.cosh_sq h; field_simp; linarith
  have hE : ∀ h : ℝ, Real.exp (-2 * s) * (Real.exp (2 * h + s) / Real.cosh h) ^ 2 * (1 / Real.cosh h ^ 2) =
      (Real.exp h / Real.cosh h) ^ 4 := by
    intro h
    have : Real.exp (-2 * s) * Real.exp (2 * h + s) ^ 2 = Real.exp h ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hc := (Real.cosh_pos h).ne'
    rw [neg_mul] at this ⊢
    field_simp
    exact this
  constructor
  · intro h'
    set h := Real.artanh (tc z)
    have hth : Real.sinh h / Real.cosh h = tc z := by
      rw [← Real.tanh_eq_sinh_div_cosh]; exact Real.tanh_artanh ⟨by linarith, hT1⟩
    have hh : 0 < h := Real.artanh_pos ⟨t1, hT1⟩
    obtain ⟨k1, k2⟩ := hexp h
    rw [hth] at k1 k2
    have k3 := hE h
    rw [← k1, ← k2, ← t3] at k3
    have hm : xc z + yc z = Real.exp (2 * h + s) / Real.cosh h := by
      have hp : 0 < Real.exp (2 * h + s) / Real.cosh h := div_pos (Real.exp_pos _) (Real.cosh_pos h)
      refine (pow_left_inj₀ m1.le hp.le two_ne_zero).1 ?_
      have : Real.exp (-2 * s) * ((xc z + yc z) * (xc z - yc z)) * ((xc z + yc z) ^ 2 -
          (Real.exp (2 * h + s) / Real.cosh h) ^ 2) = 0 := by linear_combination -h' - k3
      have := (mul_eq_zero.1 this).resolve_left (mul_pos (Real.exp_pos _) (mul_pos m1 n1)).ne'
      linarith
    have hn : xc z - yc z = Real.exp (-(2 * h + s)) / Real.cosh h := by
      refine mul_left_cancel₀ m1.ne' ?_
      rw [t3, k2, hm, Real.exp_neg]
      have := (Real.exp_pos (2 * h + s)).ne'
      have hc := (Real.cosh_pos h).ne'
      field_simp
    refine ⟨h, Real.arsinh (v.2.2 1 / tc z), hh, ?_⟩
    obtain ⟨c1, c2, c3, c4⟩ := sliceAmb_coords (adsBTZSign b) s h (Real.arsinh (v.2.2 1 / tc z))
    refine kAmb_two_ext ?_ ?_ ?_ ?_
    · rw [c1, Real.cosh_eq (2 * h + s)]
      have : xc z = (Real.exp (2 * h + s) + Real.exp (-(2 * h + s))) / 2 / Real.cosh h := by
        have e : xc z = ((xc z + yc z) + (xc z - yc z)) / 2 := by ring
        rw [e, hm, hn]; ring
      rw [← this, e1, ← mul_assoc, hηη, one_mul]
    · rw [c2, hth, Real.cosh_arsinh]
      have ht : 0 < v.2.1 := by linarith
      refine (pow_left_inj₀ ht.le (by positivity) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      linarith
    · rw [c3, Real.sinh_eq (2 * h + s)]
      have : yc z = (Real.exp (2 * h + s) - Real.exp (-(2 * h + s))) / 2 / Real.cosh h := by
        have e : yc z = ((xc z + yc z) - (xc z - yc z)) / 2 := by ring
        rw [e, hm, hn]; ring
      rw [← this, e2]
    · rw [c4, hth, Real.sinh_arsinh, mul_div_cancel₀ _ t1.ne']
  · rintro ⟨h, φ, hh, hv⟩
    obtain ⟨c1, c2, c3, c4⟩ := sliceAmb_coords (adsBTZSign b) s h φ
    have hc := Real.cosh_pos h
    have hTp : 0 < Real.sinh h / Real.cosh h := div_pos (Real.sinh_pos_iff.2 hh) hc
    have hT : tc z = Real.sinh h / Real.cosh h := by
      refine (pow_left_inj₀ t1.le hTp.le two_ne_zero).1 ?_
      rw [t2, hv, c2, c4]
      linear_combination (Real.sinh h / Real.cosh h) ^ 2 * Real.cosh_sq_sub_sinh_sq φ
    have hm : xc z + yc z = Real.exp (2 * h + s) / Real.cosh h := by
      rw [e1, e2, hv, c1, c3, ← mul_assoc, hηη, one_mul, ← add_div, Real.cosh_add_sinh]
    have k3 := hE h
    obtain ⟨k1, k2⟩ := hexp h
    rw [← hT] at k1 k2
    rw [← k1, ← k2, ← t3, ← hm] at k3
    linear_combination -k3

/-- `kMetric` is invariant by `G₋₁`, on every vector. -/
theorem kMetric_smul (g : kGroup (-1) 2) (v : KAmb 2) :
    kMetric (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) v) = kMetric (-1) v := by
  have h1 := kappa_mul_kMetric (κ := -1) (by norm_num) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) v)
  have h2 := kappa_mul_kMetric (κ := -1) (by norm_num) v
  rw [g.2.1 v] at h1
  linarith

/-- **The slice less the line is a `C¹` space-like surface.** -/
theorem isSpacelikeC1_slice (s : ℝ) : (str φ₁ hζ b).IsSpacelikeC1
    (slice φ₁ ζ b (Real.exp (-2 * s)) ∩ (str φ₁ hζ b).singᶜ) := by
  rintro x ⟨-, hxs⟩ e he hxe
  haveI : Nonempty (region φ₁ ζ b) := ⟨x⟩
  rw [sing_str] at hxs
  obtain ⟨q₀, rfl⟩ := exists_cls hζ hxs
  haveI : Nonempty (wedge b) := ⟨q₀⟩
  have hη := adsBTZSign_eq b
  obtain ⟨ψ, h1, h2, h3⟩ := isLocIso_cls (φ₁ := φ₁) hζ q₀
  obtain ⟨g, hg⟩ := h3.2 q₀ h1 (fun h => h) _ ⟨OpenPartialHomeomorph.refl _, rfl, ‹_›, rfl⟩
    (by rw [OpenPartialHomeomorph.subtypeRestr_source]; trivial) e he (by rw [h2 h1]; exact hxe)
  have hN₀ : ∀ᶠ q in 𝓝 q₀, q ∈ ψ.source ∧ ψ q ∈ e.source ∧ e (ψ q) = g • (q : kModel (-1) 2) := by
    refine (show ∀ᶠ q in 𝓝 q₀, q ∈ ψ.source from ψ.open_source.mem_nhds h1).and (((ψ.continuousAt h1).eventually
      (e.open_source.mem_nhds (by rw [h2 h1]; exact hxe))).and hg)
  obtain ⟨N, hN, hNo, hqN⟩ := mem_nhds_iff.1 hN₀
  have hNs : N ⊆ ψ.source := fun q hq => (hN hq).1
  -- the lift of the slice, a point of the quadric
  set F : ℝ² → kModel (-1) 2 := fun u => ⟨sliceAmb (adsBTZSign b) s (u 0) (u 1), sliceAmb_mem hη _ _ _⟩
  have hFc : Continuous F := (contDiff_sliceAmb _ s).continuous.subtype_mk _
  have hu0 : Continuous fun u : ℝ² => u 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  set D : Set ℝ² := {u | 0 < u 0} ∩ F ⁻¹' (Subtype.val '' N)
  have hDo : IsOpen D := (isOpen_lt continuous_const hu0).inter
    (((wedge b).isOpen.isOpenMap_subtype_val N hNo).preimage hFc)
  set G : KAmb 2 →L[ℝ] KAmb 2 := LinearMap.toContinuousLinearMap
    ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)
  have hGF : ∀ u, G (F u : KAmb 2) = ((g • F u : kModel (-1) 2) : KAmb 2) := fun u => rfl
  refine ⟨ψ '' N, (ψ.isOpen_image_of_subset_source hNo hNs).mem_nhds ⟨q₀, hqN, h2 h1⟩, ?_, D, hDo,
    fun u => G (F u : KAmb 2), G.contDiff.comp_contDiffOn (contDiff_sliceAmb _ s).contDiffOn, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact (hN hq).2.1
  · -- a topological embedding
    have hi : IsEmbedding fun x : kModel (-1) 2 => ((g • x : kModel (-1) 2) : KAmb 2) :=
      IsEmbedding.subtypeVal.comp (Homeomorph.smul g).isEmbedding
    refine hi.comp (g := fun x : kModel (-1) 2 => ((g • x : kModel (-1) 2) : KAmb 2))
      (f := fun u : D => F u) ?_
    -- the inverse, on the wedge
    have hmem : ∀ u : D, F u ∈ wedge b := fun u => by
      obtain ⟨q, -, hq⟩ := u.2.2; rw [← hq]; exact q.2
    set W : D → wedge b := fun u => ⟨F u, hmem u⟩
    have hWc : Continuous W := (hFc.comp continuous_subtype_val).subtype_mk _
    set H : wedge b → ℝ² := fun q => WithLp.toLp 2 ![Real.arsinh (tc (cls hζ 0 q) / √(1 - tc (cls hζ 0 q) ^ 2)),
      Real.arsinh (((q : kModel (-1) 2) : KAmb 2).2.2 1 / tc (cls hζ 0 q))]
    have hcls : Continuous fun q : wedge b => tc (cls hζ 0 q) := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      haveI : Nonempty (region 0 ζ b) := ⟨cls hζ 0 q⟩
      obtain ⟨χ, k1, k2, -⟩ := isLocIso_cls (φ₁ := 0) hζ q
      exact continuous_tc.continuousAt.comp ((χ.continuousAt k1).congr
        (k2.eventuallyEq_of_mem (χ.open_source.mem_nhds k1)))
    have hHc : Continuous H := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      have c3 := continuous_kCoords.2.2.2
      fin_cases i
      · refine Real.continuous_arsinh.comp (hcls.div (continuous_const.sub (hcls.pow 2)).sqrt fun q => ?_)
        have a1 := tc_lt_one hζ (cls hζ 0 q)
        have a2 := tc_nonneg (cls hζ 0 q)
        exact (Real.sqrt_pos.2 (by nlinarith)).ne'
      · exact Real.continuous_arsinh.comp ((c3.comp continuous_subtype_val).div hcls
          fun q => (null_cls (φ₁ := 0) hζ q).2.2.1.ne')
    have hHW : ∀ u : D, H (W u) = u := by
      intro u
      have hh : 0 < (u : ℝ²) 0 := u.2.1
      have hc := Real.cosh_pos ((u : ℝ²) 0)
      obtain ⟨c1, c2, c3, c4⟩ := sliceAmb_coords (adsBTZSign b) s ((u : ℝ²) 0) ((u : ℝ²) 1)
      obtain ⟨-, -, t1, t2, -⟩ := null_cls (φ₁ := 0) hζ (W u)
      have hTp : 0 < Real.sinh ((u : ℝ²) 0) / Real.cosh ((u : ℝ²) 0) := div_pos (Real.sinh_pos_iff.2 hh) hc
      have hT : tc (cls hζ 0 (W u)) = Real.sinh ((u : ℝ²) 0) / Real.cosh ((u : ℝ²) 0) := by
        refine (pow_left_inj₀ t1.le hTp.le two_ne_zero).1 (t2.trans ?_)
        show ((F u : KAmb 2).2.1 + (F u : KAmb 2).2.2 1) * ((F u : KAmb 2).2.1 - (F u : KAmb 2).2.2 1) = _
        rw [show (F u : KAmb 2).2.1 = _ from c2, show (F u : KAmb 2).2.2 1 = _ from c4]
        linear_combination (Real.sinh ((u : ℝ²) 0) / Real.cosh ((u : ℝ²) 0)) ^ 2 *
          Real.cosh_sq_sub_sinh_sq ((u : ℝ²) 1)
      have hsq : √(1 - (Real.sinh ((u : ℝ²) 0) / Real.cosh ((u : ℝ²) 0)) ^ 2) = 1 / Real.cosh ((u : ℝ²) 0) := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
        have := Real.cosh_sq ((u : ℝ²) 0)
        field_simp
        linarith
      ext i
      fin_cases i
      · show Real.arsinh (tc (cls hζ 0 (W u)) / √(1 - tc (cls hζ 0 (W u)) ^ 2)) = (u : ℝ²) 0
        rw [hT, hsq]
        rw [show Real.sinh ((u : ℝ²) 0) / Real.cosh ((u : ℝ²) 0) / (1 / Real.cosh ((u : ℝ²) 0)) =
          Real.sinh ((u : ℝ²) 0) by field_simp, Real.arsinh_sinh]
      · show Real.arsinh ((F u : KAmb 2).2.2 1 / tc (cls hζ 0 (W u))) = (u : ℝ²) 1
        rw [hT, show (F u : KAmb 2).2.2 1 = _ from c4, mul_div_cancel_left₀ _ hTp.ne', Real.arsinh_sinh]
    have hW : IsEmbedding W := IsEmbedding.of_comp hWc hHc (by
      rw [show H ∘ W = Subtype.val from funext hHW]; exact IsEmbedding.subtypeVal)
    exact IsEmbedding.subtypeVal.comp hW
  · -- the image
    ext y
    constructor
    · rintro ⟨u, ⟨hu, q, hq, hqu⟩, rfl⟩
      have hqu' : ((q : kModel (-1) 2) : KAmb 2) = sliceAmb (adsBTZSign b) s (u 0) (u 1) := by rw [hqu]
      have hcq : cls hζ φ₁ q = ψ q := (h2 (hNs hq)).symm
      refine ⟨ψ q, ⟨⟨?_, ?_⟩, q, hq, rfl⟩, ?_⟩
      · rw [← hcq]; exact (slice_iff_sliceAmb hζ s q).2 ⟨_, _, hu, hqu'⟩
      · rw [← hcq, sing_str]; exact cls_notMem hζ q
      · show ((e (ψ q) : kModel (-1) 2) : KAmb 2) = _
        rw [(hN hq).2.2, hqu]; rfl
    · rintro ⟨_, ⟨⟨hz, -⟩, q, hq, rfl⟩, rfl⟩
      rw [h2 (hNs hq)] at hz
      obtain ⟨h, φ, hh, hv⟩ := (slice_iff_sliceAmb hζ s q).1 hz
      have hFq : F (WithLp.toLp 2 ![h, φ]) = q := Subtype.ext (by simp only [F]; rw [hv]; simp)
      refine ⟨WithLp.toLp 2 ![h, φ], ⟨by simpa using hh, q, hq, hFq.symm⟩, ?_⟩
      show G (F _ : KAmb 2) = ((e (ψ q) : kModel (-1) 2) : KAmb 2)
      rw [(hN hq).2.2, hFq]; rfl
  · -- the metric
    rintro u ⟨hu, -⟩ v hv
    have hu : 0 < u 0 := hu
    have hd := (G.hasFDerivAt.comp u
      ((contDiff_sliceAmb (adsBTZSign b) s).differentiable one_ne_zero u).hasFDerivAt).fderiv
    have hd' : fderiv ℝ (fun u => G (F u : KAmb 2)) u =
      G.comp (fderiv ℝ (fun u : ℝ² => sliceAmb (adsBTZSign b) s (u 0) (u 1)) u) := hd
    rw [hd']
    refine lt_of_lt_of_eq ?_ ((kMetric_smul g _).trans (kMetric_fderiv_sliceAmb hη s u v)).symm
    have hc := Real.cosh_pos (u 0)
    have ht : 0 < Real.sinh (u 0) / Real.cosh (u 0) := div_pos (Real.sinh_pos_iff.2 hu) hc
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i; exacts [h0, h1])
      rw [h0]; positivity
    · positivity

/-- **The slice is a space-like surface of record** (l.2368–2369). -/
theorem isSpacelikeSurface_slice (s : ℝ) :
    (str φ₁ hζ b).IsSpacelikeSurface (slice φ₁ ζ b (Real.exp (-2 * s))) :=
  ⟨isClosed_slice _, isEdgeless_slice hζ _, (isAcausal_slice hζ _).isLocallyAcausal,
    isSpacelikeC1_slice hζ s⟩

end Smooth

/-! ## 11. No Cauchy surface through the line is a disc -/

section Cauchy

variable (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (b : Bool)

/-- The point of the line of abscissa `σ`, `y₁/(η x₀) = tanh σ`. -/
def linePt (σ : ℝ) : region φ₁ ζ b :=
  ⟨adsBTZQuadClass φ₁ hζ (adsBTZLinePt (adsBTZSign_eq b) σ),
    ((adsBTZRayOpens_inter_line φ₁ hζ (m := 1) (ε := 1) (adsBTZSign_eq b)).symm.subset
      ⟨_, (adsBTZHalfLine_eq_image (adsBTZSign_eq b)).symm.subset ⟨σ, by
        show 1 * Real.tanh σ < 1
        rw [one_mul]; exact Real.tanh_lt_one σ, rfl⟩, rfl⟩).1⟩

variable {φ₁ b}

theorem linePt_spec (σ : ℝ) : linePt φ₁ hζ b σ ∈ lineIn φ₁ ζ b ∧ xc (linePt φ₁ hζ b σ) = Real.cosh σ ∧
    yc (linePt φ₁ hζ b σ) = Real.sinh σ := by
  obtain ⟨h0, h1, h2⟩ := adsBTZLinePt_coords (adsBTZSign_eq b) σ
  obtain ⟨e1, e2⟩ := x₀_y₁_adsBTZQuadClass φ₁ hζ (adsLiftE_mem_hat (adsBTZSign_eq b) h0 h1 h2) h0.ge
  refine ⟨adsBTZQuadClass_mem_line φ₁ hζ (adsBTZSign_eq b) h0 h1 h2, ?_, ?_⟩
  · rw [xc, linePt, e1]
    show adsBTZSign b * (adsBTZSign b * Real.cosh σ) = _
    rw [← mul_assoc, adsBTZ_sign_mul_self (adsBTZSign_eq b), one_mul]
  · rw [yc, linePt, e2]; simp [adsBTZLinePt, eSp]

theorem exists_linePt {y : region φ₁ ζ b} (hy : y ∈ lineIn φ₁ ζ b) : ∃ σ, linePt φ₁ hζ b σ = y := by
  obtain ⟨v, hv, h⟩ := (adsBTZRayOpens_inter_line φ₁ hζ (m := 1) (ε := 1) (adsBTZSign_eq b)).subset
    ⟨y.2, hy⟩
  obtain ⟨σ, -, rfl⟩ := (adsBTZHalfLine_eq_image (adsBTZSign_eq b)).subset hv
  exact ⟨σ, Subtype.ext h⟩

/-- **The column over `(σ, φ)`**, the time-like geodesic orthogonal to the line at `σ`, in the quadric. -/
def colAmb (η σ φ r : ℝ) : KAmb 2 := (η * (√(1 - r ^ 2) * Real.cosh σ), (r * Real.cosh φ,
  (WithLp.toLp 2 ![√(1 - r ^ 2) * Real.sinh σ, r * Real.sinh φ] : EuclideanSpace ℝ (Fin 2))))

theorem colAmb_coords (η σ φ r : ℝ) : (colAmb η σ φ r).1 = η * (√(1 - r ^ 2) * Real.cosh σ) ∧
    (colAmb η σ φ r).2.1 = r * Real.cosh φ ∧ (colAmb η σ φ r).2.2 0 = √(1 - r ^ 2) * Real.sinh σ ∧
    (colAmb η σ φ r).2.2 1 = r * Real.sinh φ := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [colAmb]

theorem continuous_colAmb (η σ φ : ℝ) : Continuous (colAmb η σ φ) := by
  have h : Continuous fun r : ℝ => √(1 - r ^ 2) := by fun_prop
  refine (continuous_const.mul (h.mul continuous_const)).prodMk ((continuous_id.mul continuous_const).prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)))
  fin_cases i
  · exact h.mul continuous_const
  · exact continuous_id.mul continuous_const

theorem colAmb_mem {η : ℝ} (hη : η = 1 ∨ η = -1) (σ φ : ℝ) {r : ℝ} (hr : r ^ 2 ≤ 1) :
    colAmb η σ φ r ∈ kModel (-1) 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := colAmb_coords η σ φ r
  rw [mem_kModel_coord, h1, h2, h3, h4]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - r ^ 2 by linarith)
  linear_combination (√(1 - r ^ 2)) ^ 2 * Real.cosh σ ^ 2 * adsBTZ_sign_mul_self hη +
    (√(1 - r ^ 2)) ^ 2 * Real.cosh_sq_sub_sinh_sq σ + r ^ 2 * Real.cosh_sq_sub_sinh_sq φ + h

theorem colAmb_wedge (σ φ : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (⟨colAmb (adsBTZSign b) σ φ r, colAmb_mem (adsBTZSign_eq b) σ φ (by nlinarith [hr.1, hr.2])⟩ :
      kModel (-1) 2) ∈ wedge b := by
  obtain ⟨h1, h2, h3, h4⟩ := colAmb_coords (adsBTZSign b) σ φ r
  have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by nlinarith [hr.1, hr.2])
  refine mem_wedge_iff.2 ⟨?_, ?_⟩
  · show |(colAmb _ σ φ r).2.2 1| < (colAmb _ σ φ r).2.1
    rw [h2, h4, abs_mul, abs_of_pos hr.1]
    exact mul_lt_mul_of_pos_left (abs_lt_of_sq_lt_sq (by linarith [Real.cosh_sq φ]) (Real.cosh_pos φ).le) hr.1
  · show |(colAmb _ σ φ r).2.2 0| < adsBTZSign b * (colAmb _ σ φ r).1
    rw [h1, h3, ← mul_assoc, adsBTZ_sign_mul_self (adsBTZSign_eq b), one_mul, abs_mul, abs_of_pos hs]
    exact mul_lt_mul_of_pos_left (abs_lt_of_sq_lt_sq (by linarith [Real.cosh_sq σ]) (Real.cosh_pos σ).le) hs

/-- The column in the wedge, total. -/
def colW (b : Bool) (σ φ r : ℝ) : wedge b :=
  if hr : r ∈ Ioo (0 : ℝ) 1 then ⟨_, colAmb_wedge σ φ hr⟩ else ⟨_, colAmb_wedge σ φ (r := 1 / 2) (by norm_num)⟩

theorem coe_colW (σ φ : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ((colW b σ φ r : kModel (-1) 2) : KAmb 2) = colAmb (adsBTZSign b) σ φ r := by
  rw [colW, dif_pos hr]

/-- **The column in the region**, from the line, `r = 0`, to the horizon, `r → 1`. -/
def col (σ φ r : ℝ) : region φ₁ ζ b := if r ∈ Ioo (0 : ℝ) 1 then cls hζ φ₁ (colW b σ φ r) else linePt φ₁ hζ b σ

theorem col_of_mem (σ φ : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (col hζ σ φ r : region φ₁ ζ b) = cls hζ φ₁ (colW b σ φ r) := if_pos hr

theorem col_zero (σ φ : ℝ) : (col hζ σ φ 0 : region φ₁ ζ b) = linePt φ₁ hζ b σ :=
  if_neg fun h => lt_irrefl _ h.1

/-- Along a column `y₁/(η x₀)` is constant and `τ = r`. -/
theorem col_spec (σ φ : ℝ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    yc (col hζ σ φ r : region φ₁ ζ b) / xc (col hζ σ φ r : region φ₁ ζ b) = Real.sinh σ / Real.cosh σ ∧
      tc (col hζ σ φ r : region φ₁ ζ b) = r := by
  rcases hr.1.eq_or_lt with rfl | h
  · obtain ⟨h1, h2, h3⟩ := linePt_spec (φ₁ := φ₁) hζ (b := b) σ
    rw [col_zero, h2, h3]; exact ⟨rfl, tc_of_mem hζ h1⟩
  · have hr' : r ∈ Ioo (0 : ℝ) 1 := ⟨h, hr.2⟩
    rw [col_of_mem hζ σ φ hr']
    obtain ⟨e1, e2⟩ := xy_cls (φ₁ := φ₁) hζ (colW b σ φ r)
    obtain ⟨-, -, t1, t2, -⟩ := null_cls (φ₁ := φ₁) hζ (colW b σ φ r)
    obtain ⟨c1, c2, c3, c4⟩ := colAmb_coords (adsBTZSign b) σ φ r
    have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by nlinarith [hr.1, hr.2])
    rw [coe_colW σ φ hr'] at e1 e2 t2
    constructor
    · rw [e1, e2, c1, c3, ← mul_assoc, adsBTZ_sign_mul_self (adsBTZSign_eq b), one_mul,
        mul_div_mul_left _ _ hs.ne']
    · refine (pow_left_inj₀ t1.le hr.1 two_ne_zero).1 (t2.trans ?_)
      rw [c2, c4]; linear_combination r ^ 2 * Real.cosh_sq_sub_sinh_sq φ

/-- Every point off the line is on a column. -/
theorem exists_col {z : region φ₁ ζ b} (hz : z ∉ lineIn φ₁ ζ b) :
    ∃ σ φ, ∃ r ∈ Ioo (0 : ℝ) 1, col hζ σ φ r = z := by
  obtain ⟨q, rfl⟩ := exists_cls hζ hz
  obtain ⟨p1, p2, t1, t2, t3⟩ := null_cls (φ₁ := φ₁) hζ q
  obtain ⟨e1, e2⟩ := xy_cls (φ₁ := φ₁) hζ q
  have hT1 := tc_lt_one hζ (cls hζ φ₁ q)
  obtain ⟨n1, m1⟩ := region_pos (cls hζ φ₁ q)
  have hr : tc (cls hζ φ₁ q) ∈ Ioo (0 : ℝ) 1 := ⟨t1, hT1⟩
  set r := tc (cls hζ φ₁ q)
  set X := xc (cls hζ φ₁ q)
  set Y := yc (cls hζ φ₁ q)
  set v : KAmb 2 := ((q : kModel (-1) 2) : KAmb 2)
  have hs0 : 0 < 1 - r ^ 2 := by nlinarith
  have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 hs0
  have hs2 := Real.sq_sqrt hs0.le
  refine ⟨Real.arsinh (Y / √(1 - r ^ 2)), Real.arsinh (v.2.2 1 / r), r, hr, ?_⟩
  rw [col_of_mem hζ _ _ hr]
  refine congrArg _ (Subtype.ext (Subtype.ext ?_))
  rw [coe_colW _ _ hr]
  obtain ⟨c1, c2, c3, c4⟩ := colAmb_coords (adsBTZSign b) (Real.arsinh (Y / √(1 - r ^ 2)))
    (Real.arsinh (v.2.2 1 / r)) r
  refine kAmb_two_ext ?_ ?_ ?_ ?_
  · rw [c1, Real.cosh_arsinh]
    have hX : √(1 - r ^ 2) * √(1 + (Y / √(1 - r ^ 2)) ^ 2) = X := by
      refine (pow_left_inj₀ (by positivity) (by linarith) two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ 1 + (Y / √(1 - r ^ 2)) ^ 2 by positivity), div_pow, hs2]
      field_simp
      linarith
    rw [hX, e1, ← mul_assoc, adsBTZ_sign_mul_self (adsBTZSign_eq b), one_mul]
  · rw [c2, Real.cosh_arsinh]
    refine (pow_left_inj₀ (by positivity) (by linarith : 0 ≤ v.2.1) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  · rw [c3, Real.sinh_arsinh, mul_div_cancel₀ _ hs.ne', e2]
  · rw [c4, Real.sinh_arsinh, mul_div_cancel₀ _ t1.ne']

/-- **Two points of a column are chronologically related**, also in the quadric. -/
theorem klt_colAmb (σ φ : ℝ) {r r' : ℝ} (h0 : 0 ≤ r') (h : r' < r) (h1 : r < 1) :
    Tow b (KLt (-1)) (colAmb (adsBTZSign b) σ φ r) (colAmb (adsBTZSign b) σ φ r') := by
  have hη := adsBTZSign_eq b
  have hm := colAmb_mem hη σ φ (r := r) (by nlinarith)
  have hm' := colAmb_mem hη σ φ (r := r') (by nlinarith)
  obtain ⟨c1, c2, c3, c4⟩ := colAmb_coords (adsBTZSign b) σ φ r
  obtain ⟨d1, d2, d3, d4⟩ := colAmb_coords (adsBTZSign b) σ φ r'
  have hs0 : 0 < 1 - r ^ 2 := by nlinarith
  have hs0' : 0 < 1 - r' ^ 2 := by nlinarith
  have hs := Real.sqrt_pos.2 hs0
  have hs' := Real.sqrt_pos.2 hs0'
  have hq := Real.sq_sqrt hs0.le
  have hq' := Real.sq_sqrt hs0'.le
  have hP : kPolar (-1) (colAmb (adsBTZSign b) σ φ r) (colAmb (adsBTZSign b) σ φ r') =
      √(1 - r ^ 2) * √(1 - r' ^ 2) + r * r' := by
    rw [kPolar_coord, c1, c2, c3, c4, d1, d2, d3, d4]
    linear_combination √(1 - r ^ 2) * √(1 - r' ^ 2) * Real.cosh σ ^ 2 * adsBTZ_sign_mul_self hη +
      √(1 - r ^ 2) * √(1 - r' ^ 2) * Real.cosh_sq_sub_sinh_sq σ + r * r' * Real.cosh_sq_sub_sinh_sq φ
  set S := √(1 - r ^ 2)
  set S' := √(1 - r' ^ 2)
  have hrr : 0 ≤ r * r' := mul_nonneg (by linarith) h0
  have hlt : S * S' < 1 - r * r' := by
    refine lt_of_pow_lt_pow_left₀ 2 (by nlinarith) ?_
    rw [mul_pow, hq, hq']
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 h)]
  have hsq : kPolar (-1) (colAmb (adsBTZSign b) σ φ r) (colAmb (adsBTZSign b) σ φ r') ^ 2 < 1 := by
    have h2 := mul_pos hs hs'
    rw [hP, sq_lt_one_iff_abs_lt_one, abs_lt]; constructor <;> linarith
  have hω : 0 < Real.cosh σ * Real.cosh φ * (S' * r - S * r') := by
    refine mul_pos (mul_pos (Real.cosh_pos σ) (Real.cosh_pos φ)) ?_
    have : S < S' := Real.sqrt_lt_sqrt hs0.le (by nlinarith)
    nlinarith
  cases b
  · refine (klt_neg_iff (by norm_num) hm' hm).2 ⟨by rw [kPolar_comm]; exact hsq, ?_⟩
    rw [c1, c2, d1, d2]; simp only [adsBTZSign, cond_false]
    refine lt_of_lt_of_eq hω ?_; ring
  · refine (klt_neg_iff (by norm_num) hm hm').2 ⟨hsq, ?_⟩
    rw [c1, c2, d1, d2]; simp only [adsBTZSign, cond_true]
    refine lt_of_lt_of_eq hω ?_; ring

/-- The interval of parameters of a column, `r = |t|`: towards the line the time increases for
`b = true` and decreases for `b = false`. -/
def colI (b : Bool) : Set ℝ := bif b then Ioc (-1) 0 else Ico 0 1

/-- `|t|` on `colI b`. -/
def colR (b : Bool) (t : ℝ) : ℝ := bif b then -t else t

theorem colR_mem {t : ℝ} (ht : t ∈ colI b) : colR b t ∈ Ico (0 : ℝ) 1 := by
  cases b
  · exact ht
  · exact ⟨by simp only [colR, cond_true]; linarith [ht.2], by simp only [colR, cond_true]; linarith [ht.1]⟩

theorem ordConnected_colI (b : Bool) : (colI b).OrdConnected := by
  cases b
  · exact ordConnected_Ico
  · exact ordConnected_Ioc

theorem zero_mem_colI (b : Bool) : (0 : ℝ) ∈ colI b := by
  cases b
  · exact ⟨le_rfl, one_pos⟩
  · exact ⟨by norm_num, le_rfl⟩

theorem colR_zero (b : Bool) : colR b 0 = 0 := by cases b <;> simp [colR]

theorem continuous_colR (b : Bool) : Continuous (colR b) := by
  cases b
  · exact continuous_id
  · exact continuous_neg

theorem continuous_cls : Continuous (cls hζ φ₁ : wedge b → region φ₁ ζ b) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  haveI : Nonempty (region φ₁ ζ b) := ⟨cls hζ φ₁ q⟩
  obtain ⟨χ, k1, k2, -⟩ := isLocIso_cls (φ₁ := φ₁) hζ q
  exact (χ.continuousAt k1).congr (k2.eventuallyEq_of_mem (χ.open_source.mem_nhds k1))

theorem continuousOn_colW (σ φ : ℝ) : ContinuousOn (colW b σ φ) (Ioo 0 1) := by
  have hind : IsInducing (fun q : wedge b => ((q : kModel (-1) 2) : KAmb 2)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  exact hind.continuousOn_iff.2 ((continuous_colAmb _ σ φ).continuousOn.congr fun r hr => coe_colW σ φ hr)

/-- **A column is a causal curve of the region.** -/
theorem causalCurveIn_col (σ φ : ℝ) :
    (causality φ₁ hζ b).CausalCurveIn ⊤ (colI b) fun t => col hζ σ φ (colR b t) := by
  refine ⟨⟨0, zero_mem_colI b⟩, ordConnected_colI b, fun a ha c hc => ⟨fun _ _ => trivial,
    fun t ht N _ htN => ?_⟩⟩
  have hI : ∀ s ∈ Icc a c, s ∈ colI b := fun s hs => (ordConnected_colI b).out ha hc hs
  -- two parameters off the line, with the curve between them inside `N`
  have key : ∀ s ∈ colI b, ∀ s' ∈ colI b, s < s' → 0 < colR b s → 0 < colR b s' →
      (∀ x ∈ Icc s s', col hζ σ φ (colR b x) ∈ N) →
      (causality φ₁ hζ b).lt N (col hζ σ φ (colR b s)) (col hζ σ φ (colR b s')) := by
    intro s hs s' hs' hss h1 h2 hN
    have hx : ∀ u ∈ Icc (0 : ℝ) 1, s + (s' - s) * u ∈ Icc s s' := fun u hu =>
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hr : ∀ u ∈ Icc (0 : ℝ) 1, colR b (s + (s' - s) * u) ∈ Ioo (0 : ℝ) 1 := fun u hu => by
      have h3 := colR_mem ((ordConnected_colI b).out hs hs' (hx u hu))
      refine ⟨?_, h3.2⟩
      obtain ⟨k1, k2⟩ := hx u hu
      cases b
      · simp only [colR, cond_false] at h1 ⊢; linarith
      · simp only [colR, cond_true] at h2 ⊢; linarith
    refine TransGen.single ⟨fun u => cls hζ φ₁ (colW b σ φ (colR b (s + (s' - s) * u))),
      isCurve_cls hζ ?_ fun u hu u' hu' huu => ?_, fun u hu => ?_, ?_, ?_⟩
    · exact (continuousOn_colW σ φ).comp ((continuous_colR b).comp (by fun_prop)).continuousOn hr
    · rw [coe_colW σ φ (hr u hu), coe_colW σ φ (hr u' hu')]
      have hlt : s + (s' - s) * u < s + (s' - s) * u' := by nlinarith
      have e1 := hr u hu
      have e2 := hr u' hu'
      cases b
      · exact klt_colAmb (b := false) σ φ e1.1.le (by simpa only [colR, cond_false] using hlt) e2.2
      · exact klt_colAmb (b := true) σ φ e2.1.le (by simp only [colR, cond_true]; linarith) e1.2
    · have := hN _ (hx u hu)
      rwa [col_of_mem hζ σ φ (hr u hu)] at this
    · have := hr 0 ⟨le_rfl, zero_le_one⟩
      rw [mul_zero, add_zero] at this
      simp only [mul_zero, add_zero, col_of_mem hζ σ φ this]
    · have := hr 1 ⟨zero_le_one, le_rfl⟩
      rw [mul_one, add_sub_cancel] at this
      simp only [mul_one, add_sub_cancel, col_of_mem hζ σ φ this]
  have htI := hI t ht
  rcases (colR_mem htI).1.eq_or_lt with h0 | h0
  · -- at the line
    have hy : col hζ σ φ (colR b t) = linePt φ₁ hζ b σ := by rw [← h0, col_zero]
    have ht0 : t = 0 := by
      cases b
      · simpa [colR] using h0.symm
      · simp only [colR, cond_true] at h0; linarith
    subst ht0
    rw [hy] at htN
    obtain ⟨l1, l2, l3⟩ := linePt_spec (φ₁ := φ₁) hζ (b := b) σ
    obtain ⟨v, hv⟩ := exists_foot hζ l1
    obtain ⟨O, hO, hOy⟩ := ltTow_foot hζ htN hv
    obtain ⟨g0, g1, g2, g3, -, hcls⟩ := hv
    obtain ⟨O', hO', hO'N⟩ := hcls N (N.isOpen.mem_nhds htN)
    have hvc : (v : KAmb 2) = colAmb (adsBTZSign b) σ φ 0 := by
      obtain ⟨c1, c2, c3, c4⟩ := colAmb_coords (adsBTZSign b) σ φ 0
      refine kAmb_two_ext ?_ (by rw [g0, c2]; ring) ?_ (by rw [g1, c4]; ring)
      · rw [c1, ← l2, g2]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, one_mul]
        rw [← mul_assoc, adsBTZ_sign_mul_self (adsBTZSign_eq b), one_mul]
      · rw [c3, ← l3, g3]; simp
    -- the column in the quadric near its foot
    obtain ⟨P, hP, hPO⟩ := mem_nhds_induced _ _ _ |>.1 (inter_mem hO hO')
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), colAmb (adsBTZSign b) σ φ (colR b s) ∈ P := by
      refine ((continuous_colAmb _ σ φ).comp (continuous_colR b)).continuousAt.eventually ?_
      rw [Function.comp_apply, colR_zero, ← hvc]; exact hP
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
    have hin : ∀ s ∈ colI b, 0 < colR b s → |s| < ε → ((colW b σ φ (colR b s) : wedge b) : kModel (-1) 2) ∈ O ∩ O' := by
      intro s hs hs0 hsε
      refine hPO ?_
      rw [mem_preimage, coe_colW σ φ ⟨hs0, (colR_mem hs).2⟩]
      exact hεP (by rwa [Real.dist_eq, sub_zero])
    have hsN : ∀ s ∈ colI b, |s| < ε → col hζ σ φ (colR b s) ∈ N := by
      intro s hs hsε
      rcases (colR_mem hs).1.eq_or_lt with h | h
      · rw [← h, col_zero]; exact htN
      · rw [col_of_mem hζ σ φ ⟨h, (colR_mem hs).2⟩]; exact hO'N _ (hin s hs h hsε).2
    have hend : ∀ s ∈ colI b, 0 < colR b s → |s| < ε →
        LtTow hζ N (col hζ σ φ (colR b s)) (col hζ σ φ 0) := by
      intro s hs h hsε
      have hm : colR b s ∈ Ioo (0 : ℝ) 1 := ⟨h, (colR_mem hs).2⟩
      rw [col_zero, col_of_mem hζ σ φ hm]
      refine (hOy _ (hin s hs h hsε).1 ?_).self_of_nhds
      rw [coe_colW σ φ hm, hvc]
      exact klt_colAmb σ φ le_rfl h hm.2
    refine ⟨-ε, ε, by linarith, by linarith, fun s hs s' hs' k1 k2 k3 => ?_⟩
    have hsa : |s| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
    have hsa' : |s'| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
    refine (causality φ₁ hζ b).le_of_lt ?_
    rcases (colR_mem (hI s hs)).1.eq_or_lt with e | e
    · -- `s = 0`: the line is in the past
      cases b
      · rw [← e]
        exact hend s' (hI s' hs') (by simp only [colR, cond_false] at e ⊢; linarith) hsa'
      · have := (hI s' hs').2
        simp only [colR, cond_true] at e; linarith
    · rcases (colR_mem (hI s' hs')).1.eq_or_lt with e' | e'
      · cases b
        · have := (hI s hs).1
          simp only [colR, cond_false] at e'; linarith
        · rw [← e']; exact hend s (hI s hs) e hsa
      · refine key s (hI s hs) s' (hI s' hs') k2 e e' fun x hx => hsN x
          ((ordConnected_colI b).out (hI s hs) (hI s' hs') hx) (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · -- off the line
    have hm : colR b t ∈ Ioo (0 : ℝ) 1 := ⟨h0, (colR_mem htI).2⟩
    have hcont : ContinuousAt (fun s => cls hζ φ₁ (colW b σ φ (colR b s))) t :=
      (continuous_cls hζ).continuousAt.comp (((continuousOn_colW σ φ).continuousAt (Ioo_mem_nhds hm.1 hm.2)).comp
        (continuous_colR b).continuousAt)
    have hev : ∀ᶠ s in 𝓝 t, colR b s ∈ Ioo (0 : ℝ) 1 ∧ cls hζ φ₁ (colW b σ φ (colR b s)) ∈ N := by
      refine ((continuous_colR b).continuousAt.eventually (Ioo_mem_nhds hm.1 hm.2)).and
        (hcont.eventually (N.isOpen.mem_nhds ?_))
      show cls hζ φ₁ (colW b σ φ (colR b t)) ∈ N
      rw [← col_of_mem hζ σ φ hm]; exact htN
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
    have hw : ∀ s, t - ε < s → s < t + ε → colR b s ∈ Ioo (0 : ℝ) 1 ∧ col hζ σ φ (colR b s) ∈ N := by
      intro s k1 k2
      obtain ⟨h1, h2⟩ := hεP (show dist s t < ε by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      exact ⟨h1, by rw [col_of_mem hζ σ φ h1]; exact h2⟩
    refine ⟨t - ε, t + ε, by linarith, by linarith, fun s hs s' hs' k1 k2 k3 => ?_⟩
    exact (causality φ₁ hζ b).le_of_lt (key s (hI s hs) s' (hI s' hs') k2 (hw s k1 (by linarith)).1.1
      (hw s' (by linarith) k3).1.1 fun x hx => (hw x (by linarith [hx.1]) (by linarith [hx.2])).2)

include hζ in
/-- On the line `nA nB = 1`, so nothing is nearer the line than one of its points. -/
theorem eq_of_closer_line {y z : region φ₁ ζ b} (hy : y ∈ lineIn φ₁ ζ b) (h : Closer nA nB tc y z) : z = y := by
  have hprod : ∀ w : region φ₁ ζ b, tc w = 0 → nA w * nB w = 1 := by
    intro w hw
    obtain ⟨n1, m1⟩ := region_pos w
    have h1 := one_sub_tc_sq w (tc_arg_nonneg hζ w)
    rw [hw] at h1
    rw [nA, nB, hw, div_mul_div_comm, div_eq_one_iff_eq (by positivity)]
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hy0 := tc_of_mem hζ hy
  have hz0 : tc z = 0 := le_antisymm (hy0 ▸ h3) (tc_nonneg z)
  have a := hprod y hy0
  have b := hprod z hz0
  have p1 := nA_pos y
  have p2 := nB_pos y
  have p3 := nA_pos z
  have p4 := nB_pos z
  exact h4 (by nlinarith) (by nlinarith)

/-- **A column is inextensible.** -/
theorem inextensible_col (σ φ : ℝ) :
    (causality φ₁ hζ b).Inextensible ⊤ (colI b) fun t => col hζ σ φ (colR b t) := by
  refine ⟨causalCurveIn_col hζ σ φ, ?_⟩
  rintro ⟨I', c', hc', ⟨ψ, hψ, hψI, hψo, hψc⟩, t', ht', hnew⟩
  have hnot : t' ∉ ψ '' colI b := by
    rintro ⟨t, ht, rfl⟩; exact hnew t ht (hψc t ht)
  have hle : ∀ t ∈ colI b, t' ≤ ψ t → Tow b (Closer nA nB tc) (c' t') (col hζ σ φ (colR b t)) :=
    fun t ht h => by
      have := hc'.le_of_le ht' (hψI ht) h
      rw [hψc t ht] at this
      exact closer_of_le hζ this
  have hge : ∀ t ∈ colI b, ψ t ≤ t' → Tow b (Closer nA nB tc) (col hζ σ φ (colR b t)) (c' t') :=
    fun t ht h => by
      have := hc'.le_of_le (hψI ht) ht' h
      rw [hψc t ht] at this
      exact closer_of_le hζ this
  -- every point of the column is on the same side of the new one
  have hside : ∀ t ∈ colI b, ψ 0 ≤ t' ↔ ψ t ≤ t' := by
    intro t ht
    have h0 := zero_mem_colI b
    constructor
    · intro h; by_contra hn
      exact hnot (hψo.out ⟨0, h0, rfl⟩ ⟨t, ht, rfl⟩ ⟨h, (not_le.1 hn).le⟩)
    · intro h; by_contra hn
      exact hnot (hψo.out ⟨t, ht, rfl⟩ ⟨0, h0, rfl⟩ ⟨h, (not_le.1 hn).le⟩)
  -- a point beyond the horizon end
  have hhor : ∀ z : region φ₁ ζ b, (∀ r ∈ Ico (0 : ℝ) 1, Closer nA nB tc z (col hζ σ φ r)) → False := by
    intro z hz
    have hprod : ∀ r ∈ Ico (0 : ℝ) 1, (1 + r) ≤ nA z * nB z * (1 - r) := by
      intro r hr
      obtain ⟨h1, h2, -, -⟩ := hz r hr
      obtain ⟨-, ht⟩ := col_spec (φ₁ := φ₁) hζ (b := b) σ φ hr
      set w : region φ₁ ζ b := col hζ σ φ r
      obtain ⟨n1, m1⟩ := region_pos w
      have k := one_sub_tc_sq w (tc_arg_nonneg hζ w)
      rw [ht] at k
      have e : nA w * nB w * (1 - r) = 1 + r := by
        rw [nA, nB, ht, div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (by positivity)]
        linear_combination (-(1 + r)) * k
      rw [← e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (nB_pos w).le (nA_pos z).le) (by linarith [hr.2])
    have hK : 0 < nA z * nB z := mul_pos (nA_pos z) (nB_pos z)
    set K := nA z * nB z
    have := hprod (K / (K + 1)) ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    have e : K * (1 - K / (K + 1)) = K / (K + 1) := by field_simp; ring
    rw [e] at this
    linarith
  have hall : ∀ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ colI b, colR b t = r := by
    intro r hr
    cases b
    · exact ⟨r, hr, rfl⟩
    · exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by simp [colR]⟩
  have h0 := zero_mem_colI b
  have hl := (linePt_spec (φ₁ := φ₁) hζ (b := b) σ).1
  have hstop : ∀ z : region φ₁ ζ b, (Closer nA nB tc (col hζ σ φ (colR b 0)) z) → z ≠ col hζ σ φ (colR b 0) →
      False := by
    intro z hz hne
    rw [colR_zero, col_zero] at hz hne
    exact hne (eq_of_closer_line hζ hl hz)
  have hne := hnew 0 h0
  rcases le_total (ψ 0) t' with h | h
  · cases b
    · refine hhor (c' t') fun r hr => ?_
      obtain ⟨t, ht, rfl⟩ := hall r hr
      exact hge t ht ((hside t ht).1 h)
    · exact hstop _ (hge 0 h0 h) hne
  · cases b
    · exact hstop _ (hle 0 h0 h) hne
    · refine hhor (c' t') fun r hr => ?_
      obtain ⟨t, ht, rfl⟩ := hall r hr
      refine hle t ht ?_
      by_contra hn
      exact hnot (hψo.out ⟨t, ht, rfl⟩ ⟨0, h0, rfl⟩ ⟨(not_le.1 hn).le, h⟩)

/-- **A Cauchy surface through a point `y` of the line is cut by `y`**: `S ∖ {y}` is not connected. -/
theorem cauchy_through_line {S : Set (region φ₁ ζ b)} (hS : (causality φ₁ hζ b).IsCauchySurface S)
    {y : region φ₁ ζ b} (hy : y ∈ lineIn φ₁ ζ b) (hyS : y ∈ S) :
    ¬ IsPreconnected (S \ {y}) ∧ ¬ Nonempty (S ≃ₜ ℂ) := by
  obtain ⟨σ₀, rfl⟩ := exists_linePt hζ hy
  set F : region φ₁ ζ b → ℝ := fun z => yc z / xc z
  have hF : Continuous F := continuous_yc.div continuous_xc fun z => by
    obtain ⟨h1, h2⟩ := region_pos z; intro h; linarith
  have hratio : ∀ σ, Real.sinh σ / Real.cosh σ = Real.tanh σ := fun σ => (Real.tanh_eq_sinh_div_cosh σ).symm
  have hcol : ∀ σ φ, ∀ t ∈ colI b, F (col hζ σ φ (colR b t)) = Real.tanh σ := fun σ φ t ht => by
    rw [← hratio]; exact (col_spec hζ σ φ (colR_mem ht)).1
  -- the points of `S` over the abscissa of `y`
  have honly : ∀ z ∈ S, F z = Real.tanh σ₀ → z = linePt φ₁ hζ b σ₀ := by
    intro z hz hFz
    have hin : ∃ φ, z ∈ (fun t => col hζ σ₀ φ (colR b t)) '' colI b := by
      by_cases hzl : z ∈ lineIn φ₁ ζ b
      · obtain ⟨σ, rfl⟩ := exists_linePt hζ hzl
        refine ⟨0, 0, zero_mem_colI b, ?_⟩
        have h1 := hcol σ 0 0 (zero_mem_colI b)
        rw [colR_zero, col_zero, hFz] at h1
        simp only [colR_zero, col_zero, strictMono_tanh.injective h1]
      · obtain ⟨σ, φ, r, hr, rfl⟩ := exists_col hζ hzl
        have h1 := (col_spec (φ₁ := φ₁) hζ (b := b) σ φ ⟨hr.1.le, hr.2⟩).1
        rw [hratio] at h1
        have h2 : σ = σ₀ := strictMono_tanh.injective (h1.symm.trans hFz)
        subst h2
        refine ⟨φ, colR b r, ?_, ?_⟩
        · cases b
          · exact ⟨hr.1.le, hr.2⟩
          · exact ⟨by simp only [colR, cond_true]; linarith [hr.2], by simp only [colR, cond_true]; linarith [hr.1]⟩
        · have : colR b (colR b r) = r := by cases b <;> simp [colR]
          simp only [this]
    obtain ⟨φ, hin⟩ := hin
    obtain ⟨x, -, hx⟩ := hS _ _ (inextensible_col hζ σ₀ φ)
    have h1 := hx z ⟨hin, hz⟩
    have h2 := hx (linePt φ₁ hζ b σ₀) ⟨⟨0, zero_mem_colI b, by simp only [colR_zero, col_zero]⟩, hyS⟩
    rw [h1, h2]
  -- and over every other
  have hmeet : ∀ σ, ∃ z ∈ S, F z = Real.tanh σ := by
    intro σ
    obtain ⟨x, ⟨⟨t, ht, hx⟩, hxS⟩, -⟩ := hS _ _ (inextensible_col hζ σ 0)
    exact ⟨x, hxS, by rw [← hx]; exact hcol σ 0 t ht⟩
  have hcut : ¬ IsPreconnected (S \ {linePt φ₁ hζ b σ₀}) := by
    intro hc
    obtain ⟨z₁, h1, e1⟩ := hmeet (σ₀ - 1)
    obtain ⟨z₂, h2, e2⟩ := hmeet (σ₀ + 1)
    have hF₀ : F (linePt φ₁ hζ b σ₀) = Real.tanh σ₀ := by
      have := hcol σ₀ 0 0 (zero_mem_colI b); rwa [colR_zero, col_zero] at this
    have l1 : F z₁ < Real.tanh σ₀ := by rw [e1]; exact strictMono_tanh (by linarith)
    have l2 : Real.tanh σ₀ < F z₂ := by rw [e2]; exact strictMono_tanh (by linarith)
    obtain ⟨z, hz, hz'⟩ := hc.intermediate_value (a := z₁) (b := z₂) ⟨h1, fun h => by
      rw [mem_singleton_iff.1 h, hF₀] at l1; exact lt_irrefl _ l1⟩ ⟨h2, fun h => by
      rw [mem_singleton_iff.1 h, hF₀] at l2; exact lt_irrefl _ l2⟩ hF.continuousOn ⟨l1.le, l2.le⟩
    exact hz.2 (honly z hz.1 hz')
  refine ⟨hcut, fun ⟨e⟩ => hcut ?_⟩
  have h := (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
    (e ⟨_, hyS⟩)).isPreconnected.image (fun w => ((e.symm w : S) : region φ₁ ζ b))
    (continuous_subtype_val.comp e.symm.continuous).continuousOn
  convert h using 1
  ext z
  constructor
  · rintro ⟨hz, hne⟩
    refine ⟨e ⟨z, hz⟩, fun h => hne ?_, by simp⟩
    exact congrArg Subtype.val (e.injective h)
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(e.symm w).2, fun h => hw ?_⟩
    rw [mem_singleton_iff, ← e.symm_apply_eq]
    exact Subtype.ext h

end Cauchy

/-! ## 12. The statements -/

section Statements

variable (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (b : Bool)

variable {φ₁ b} in
/-- On the line `nA nB³ = e^{−2σ}`: each slice crosses the line in one point, and each point of the line
is on one slice. -/
theorem linePt_mem_slice_iff (σ s : ℝ) :
    linePt φ₁ hζ b σ ∈ slice φ₁ ζ b (Real.exp (-2 * s)) ↔ σ = s := by
  obtain ⟨h1, h2, h3⟩ := linePt_spec (φ₁ := φ₁) hζ (b := b) σ
  rw [slice, mem_setOf_eq, nA, nB, tc_of_mem hζ h1, h2, h3, Real.cosh_sub_sinh, Real.cosh_add_sinh, add_zero,
    one_div, one_div, ← Real.exp_neg, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.exp_eq_exp]
  push_cast
  constructor <;> intro h <;> linarith

variable {φ₁ b} in
theorem slice_inter_line (s : ℝ) :
    slice φ₁ ζ b (Real.exp (-2 * s)) ∩ lineIn φ₁ ζ b = {linePt φ₁ hζ b s} := by
  ext z
  constructor
  · rintro ⟨hz, hzl⟩
    obtain ⟨σ, rfl⟩ := exists_linePt hζ hzl
    rw [(linePt_mem_slice_iff hζ σ s).1 hz]; rfl
  · rintro rfl
    exact ⟨(linePt_mem_slice_iff hζ s s).2 rfl, (linePt_spec hζ s).1⟩

/-- The region is a singular AdS spacetime. -/
theorem isSingularAdSSpacetime_region : IsSingularAdSSpacetime (region φ₁ ζ b) (str φ₁ hζ b) :=
  (adsBTZSpace_singular φ₁ hζ).2.2.1.1.restrictOpens (region φ₁ ζ b)

/-- Its singular set is one singular line. -/
theorem isSingularLine_region : (str φ₁ hζ b).IsSingularLine (str φ₁ hζ b).sing := by
  refine ⟨?_, subset_rfl, fun x hx => ?_⟩
  · have : (str φ₁ hζ b).sing = range (linePt φ₁ hζ b) := by
      rw [sing_str]
      ext z
      exact ⟨fun h => exists_linePt hζ h, by rintro ⟨σ, rfl⟩; exact (linePt_spec hζ σ).1⟩
    rw [this]
    exact isConnected_range ((continuous_adsBTZQuadClass_linePt φ₁ hζ (adsBTZSign_eq b)).subtype_mk _)
  · obtain ⟨L, i, K, Δ, h, -⟩ := hasLineClass_lineIn hζ (sing_str φ₁ hζ b ▸ hx)
    exact ⟨hx, L, i, K, Δ, h⟩

/-- **A space-like slice through every point of a BTZ-like line, and no cylindrical neighbourhood**: for
both lines of `ℬ`, `b = true` the future one and `b = false` the past one, every `φ₁` and `ζ > 0`. `M` is
the region `|y₁| < η x₀` of `ℬ`. For every point `p` of its line:
1. `M` is a singular AdS spacetime homeomorphic to `ℂ × ℝ`, whose singular set is one singular line, and its
   relations of record are a Causality `C`;
2. every point of the line is of class `{btzFuture}` (`b = true`) or `{btzPast}`;
3. a space-like surface of record `S`, homeomorphic to `ℂ`, acausal in `M`, crosses the line at `p` only;
4. `I⁺(p) = ∅` (`b = true`) or `I⁻(p) = ∅`;
5. no neighbourhood of `p` is cylindrical, for any type `T` of the slices `S₋`, `S₊`. -/
theorem slice_through_btzLike {p : region φ₁ ζ b} (hp : p ∈ (str φ₁ hζ b).sing) :
    let A := str φ₁ hζ b
    let C := causality φ₁ hζ b
    (IsSingularAdSSpacetime (region φ₁ ζ b) A ∧ Nonempty (region φ₁ ζ b ≃ₜ ℂ × ℝ) ∧
      A.IsSingularLine A.sing ∧ C.toPrecausality = A.precausality) ∧
    A.HasLineClass p {bif b then .btzFuture else .btzPast} ∧
    (∃ S, p ∈ S ∧ A.IsSpacelikeSurface S ∧ A.IsAcausal S ∧ (∀ x ∈ S, ∀ y ∈ S, C.le ⊤ x y → x = y) ∧
      Nonempty (S ≃ₜ ℂ) ∧ S ∩ A.sing = {p}) ∧
    (bif b then C.Iplus ⊤ {p} else C.Iminus ⊤ {p}) = ∅ ∧
    ∀ (T : Type*) [TopologicalSpace T] (U : Set (region φ₁ ζ b)), ¬ A.IsCylindrical C T p U := by
  intro A C
  have hl : p ∈ lineIn φ₁ ζ b := sing_str φ₁ hζ b ▸ hp
  have hτ := hasLineType_lineIn hζ hl
  obtain ⟨s, rfl⟩ := exists_linePt hζ hl
  refine ⟨⟨isSingularAdSSpacetime_region φ₁ hζ b, ⟨regionHomeoPlane hζ⟩, isSingularLine_region φ₁ hζ b, rfl⟩,
    ?_, ⟨slice φ₁ ζ b (Real.exp (-2 * s)), (linePt_mem_slice_iff hζ s s).2 rfl, isSpacelikeSurface_slice hζ s,
      isAcausal_slice hζ _, fun x hx y hy h => eq_of_le_slice hζ hx hy h,
      ⟨(sliceHomeo hζ (Real.exp_pos _)).trans Homeomorph.unitBall.symm⟩, ?_⟩, ?_, fun T _ U => ?_⟩
  · have h := hasLineClass_lineIn hζ hl
    cases b
    · simpa [adsBTZLineType, adsBTZSign] using h
    · have h1 : ¬ (-1 : ℝ) = 1 := by norm_num
      simpa [adsBTZLineType, adsBTZSign, h1] using h
  · rw [sing_str]; exact slice_inter_line hζ s
  · cases b
    · exact Iminus_eq_empty (Or.inl hτ)
    · exact Iplus_eq_empty (Or.inl hτ)
  · refine isCylindrical_false_of_btzLike (C := C) rfl ?_ hτ U
    cases b
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl

/-- **The first sentence of the remark l.3035–3036 for all singular AdS spacetimes**, « spacelike slice »
being read closed, edgeless, space-like and acausal, with the slice through `p` of the type `T` of
`M ≃ₜ T × ℝ`. -/
def RemarkForAllLines : Prop :=
  ∀ (M T : Type) [TopologicalSpace M] [TopologicalSpace T] (A : SingularKStructure (-1) M)
    (C : Causal.Causality M), IsSingularAdSSpacetime M A → C.toPrecausality = A.precausality →
    Nonempty (M ≃ₜ T × ℝ) → ∀ S : Set M, A.IsSpacelikeSurface S → A.IsAcausal S → Nonempty (S ≃ₜ T) →
    ∀ p ∈ S, (𝓝 p).HasBasis (A.IsCylindrical C T p) id

/-- **The sentence is false when the singular lines may be BTZ-like**, already for `ℂ × ℝ`, with one
singular line. -/
theorem remarkForAllLines_false : ¬ RemarkForAllLines := by
  intro h
  have hp : linePt 0 one_pos true 0 ∈ (str 0 one_pos true).sing := by
    rw [sing_str]; exact (linePt_spec one_pos 0).1
  obtain ⟨⟨h1, h2, -, h3⟩, -, ⟨S, hpS, h4, h5, -, h6, -⟩, -, h7⟩ := slice_through_btzLike 0 one_pos true hp
  obtain ⟨U, hU, -⟩ := (h _ ℂ _ _ h1 h3 h2 S h4 h5 h6 _ hpS).mem_iff.1 univ_mem
  exact h7 ℂ U hU

/-- **Instance**, `φ₁ = 0`, `ζ = 1`, the future line: the point `p = (−1, 0, 0, 0)` of `c₊`; the slice of `p`
is `(1 + τ)⁴ = (−x₀ − y₁)(−x₀ + y₁)³`, it contains `p` and a regular point, and has no other point on the
line; the point `q ≠ p` of the line of abscissa `1` is on another slice. -/
theorem instance_future :
    let A := str 0 one_pos true
    let p := linePt 0 one_pos true 0
    let q := linePt 0 one_pos true 1
    xc p = 1 ∧ yc p = 0 ∧ p ∈ A.sing ∧ q ∈ A.sing ∧ p ≠ q ∧ p ∈ slice 0 1 true 1 ∧ q ∉ slice 0 1 true 1 ∧
      (∃ z ∈ slice 0 1 true 1, z ∉ A.sing) ∧ A.IsSpacelikeSurface (slice 0 1 true 1) ∧
      ∀ U : Set (region 0 1 true), ¬ A.IsCylindrical (causality 0 one_pos true) ℂ p U := by
  intro A p q
  have hs : A.sing = lineIn 0 1 true := sing_str 0 one_pos true
  obtain ⟨p1, p2, p3⟩ := linePt_spec (φ₁ := 0) one_pos (b := true) 0
  obtain ⟨q1, q2, q3⟩ := linePt_spec (φ₁ := 0) one_pos (b := true) 1
  have hK : Real.exp (-2 * 0) = 1 := by simp
  have hpS := (linePt_mem_slice_iff (φ₁ := 0) one_pos (b := true) 0 0).2 rfl
  have hqS := fun h => one_ne_zero ((linePt_mem_slice_iff (φ₁ := 0) one_pos (b := true) 1 0).1 h)
  have hsl := isSpacelikeSurface_slice (φ₁ := 0) one_pos (b := true) 0
  rw [hK] at hpS hqS hsl
  have hpA : p ∈ A.sing := hs ▸ p1
  refine ⟨by rw [p2, Real.cosh_zero], by rw [p3, Real.sinh_zero], hpA, hs ▸ q1, fun h : p = q => hqS (show q ∈ slice 0 1 true 1 from h ▸ (show p ∈ slice 0 1 true 1 from hpS)), hpS,
    hqS, ?_, hsl, fun U => (slice_through_btzLike 0 one_pos true hpA).2.2.2.2 ℂ U⟩
  set w : Metric.ball (0 : ℂ) 1 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num⟩
  refine ⟨(sliceHomeo (φ₁ := 0) one_pos (b := true) (K := 1) one_pos).symm w, Subtype.coe_prop _, fun h => ?_⟩
  have h0 := tc_of_mem one_pos (hs ▸ h)
  rw [← norm_zc one_pos] at h0
  have e : sliceHomeo (φ₁ := 0) one_pos (b := true) (K := 1) one_pos
      ((sliceHomeo (φ₁ := 0) one_pos (b := true) (K := 1) one_pos).symm w) = w :=
    Homeomorph.apply_symm_apply _ _
  have e' : zc one_pos ((sliceHomeo (φ₁ := 0) one_pos (b := true) (K := 1) one_pos).symm w).1 = (w : ℂ) :=
    congrArg Subtype.val e
  rw [e'] at h0
  norm_num [w] at h0

end Statements

end BTZSlice

end GX
