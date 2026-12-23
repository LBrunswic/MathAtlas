import GX.BBS.HSPhotonSingular

/-!
# BBS § 5, research: near a light-like point of degree `2` the de Sitter points, and the hyperbolic points, are joined; near one of degree `0` all the points are of one kind

Target `T-bbs-photon-sides` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N62 § 4),
the local half: the surface statements are in `GX.BBS.HSPhotonSides`.
`papers/bbs/legacy/labeled/colI_v1.tex` l.1898–1902 and l.1866–1890. No label is marked: the text of
§ 5 between its opening and `bbsprop:hypdegree0` carries no `\label`. Imports the strict
`GX.BBS.HSPhotonSingular` only (no `Causal.*`, DEC-33).

> Consider a closed annulus $A$ in $\Sigma$ containing $C$ so that all HS-singularities in $A$ lie in
> $C$. Consider first the hyperbolic side, *i.e.* the component $A_{H}$ of $A \setminus C$ comprising
> time-like elements. Reducing $A$ if necessary we can assume that $A_{H}$ is contained in one
> hyperbolic region. (l.1898–1901, line breaks dropped)

N62 § 4 [r]: « At an apex of degree `2`: with `B`, `Q` and `τ` of HSPhotonApexArcs, the de Sitter
points of small height are those with `2 cos t B + sin t Q > 0`; over `B ≥ 0` they are joined to each
other at fixed height, over `B < 0` one goes up to a height `δ′` above the arc `t = τ(s)` and then
along that height to the zero of `B` […]. The hyperbolic points form a set over the one interval
`B < 0` whose fibres are intervals starting at `0`. »

## Main declarations (all proved, 0 `sorry`)

Notation: `p = C.pt` light-like, `w = Δ.vlift`, `B = Δ.photonB`, `Q = Δ.photonQ`, `F(s, t) =
2 cos t B(s) + sin t Q(s)` (`lightF`). All names in `GX.PhotonSides`.

* **(1) The plane.** `exists_ht_pos`: over a compact set where `B ≥ 0`, with `Q > 0` at the zeros of
  `B`, `F > 0` at every small height. `lightF_pos_up`, `lightF_neg_down`: over `B < 0`, `F > 0`
  persists upwards and `F < 0` downwards (heights `< π/2`). `TwoZeros`: the profile of degree `2`
  (`B > 0` on `]a, b[`, `B < 0` on `]b, a + 1[`, `Q > 0` at `a` and `b`). `PlaneGerm R`: for every
  `δ`, a connected subset of `{0 < t < δ} ∩ {R}` which meets the `ℤ`-orbit of every point of `{R}`
  of small height. `TwoZeros.planeGerm_pos`, `TwoZeros.planeGerm_neg`: `{F > 0}` and `{F < 0}` have
  one. `exists_twoZeros`: two zeros in a period with a change of sign at each give the profile.
* **(2) Light-like cone charts.** `LightChart A x Δ φ`: `φ` carries a neighbourhood of the photon
  `x` into `𝔢(L)`, `x ↦ p̄`, and near `x` the piece of a point is that of `arcPt p w(s) t`.
  `exists_lightChart_of_isApexLink` (a singular photon), `exists_lightChart_of_regular` (a regular
  photon, through the regular link and `GX.GammaLinkCircle.DevData.regular_susp`).
  `LightChart.mem_dsPart_iff`, `LightChart.mem_hypAll_iff`: `[E s, t]` is a point of `dS²(Σ)` iff
  `F(s, t) > 0`, of `hypAll A = ℍ²₊(Σ) ∪ ℍ²₋(Σ)` iff `F(s, t) < 0`.
* **(3) Germs.** `OneGerm S x`: every neighbourhood `V` of `x` contains a connected `K ⊆ S` which
  contains all the points of `S` near `x`. `OneGerm.exists_component`: then near `x` all of `S` lies
  in one component of `S`, the only one with `x` in its closure. `LightChart.oneGerm`: from the
  plane to the surface.
* **(4) The two degrees.** `LightChart.germs_of_ncard_two`: with two zeros of `B` in a period,
  `dS²(Σ)` and `ℍ²(Σ)` have one germ each at `x` (types `.lightlike b c 2`, for the two values of `c`,
  and `.trivialHolonomy 2`, by the counts of the strict library).
  `photonB_neg_of_cuspidal`, `photonB_pos_of_extremeBTZ`: `B < 0` everywhere for the type
  `.cuspidal b`, `B > 0` for `.extremeBTZ b`, for every developing data;
  `LightChart.punctured`: then a punctured neighbourhood of `x` is of one kind.

## Hypothesis checklist

| N62 § 4 / BBS | here |
|---|---|
| « an apex of degree `2` » | ✓ two zeros of `B` in a period; the sign `c` of the light-like type is not used |
| « up to a height `δ′` above the arc, `τ` being `< δ′` between » | ⚠ weakened: `τ` is not used. One fixed height overhangs the zeros a little by continuity, and beyond the overhang `F < 0` at small height |
| « the hyperbolic points lie over the one interval `B < 0` with fibres `]0, g(s)[` » | ✓ as « `F < 0` persists downwards » |
| a regular photon | ✓ the same statement through the regular link |

## SCOPE (disclosed)

* **(a)** `OneGerm` gives connected sets, not arcs; the sets `K` used are unions of horizontal and
  vertical segments of the coordinates `(s, t)`.
* **(b)** No homeomorphism of a neighbourhood with a disc cut by an arc is claimed.
* **(c)** Degree `≥ 4` is not treated (`k ≥ 4` zeros of `B` in a period).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through the
strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology GX

namespace GX.PhotonSides

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The plane: the two signs of `2 cos t B(s) + sin t Q(s)` near `t = 0` -/

section Plane

/-- `F(s, t) = 2 cos t B(s) + sin t Q(s)`: its sign is that of the quadratic form at `[E s, t]`. -/
def lightF (B Q : ℝ → ℝ) (s t : ℝ) : ℝ := 2 * Real.cos t * B s + Real.sin t * Q s

variable {B Q : ℝ → ℝ}

theorem continuous_lightF (hB : Continuous B) (hQ : Continuous Q) :
    Continuous fun p : ℝ × ℝ => lightF B Q p.1 p.2 := by
  unfold lightF; fun_prop

/-- **Over a compact set where `B ≥ 0`, and `Q > 0` at the zeros of `B`, `F` is positive at every
small height.** -/
theorem exists_ht_pos (hB : Continuous B) (hQ : Continuous Q) {J : Set ℝ} (hJ : IsCompact J)
    (h : ∀ s ∈ J, 0 ≤ B s ∧ (B s = 0 → 0 < Q s)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ s ∈ J, ∀ t, 0 < t → t < h₀ → 0 < lightF B Q s t := by
  have hZ : IsCompact (J ∩ {s | Q s ≤ 0}) := hJ.inter_right (isClosed_le hQ continuous_const)
  obtain ⟨c, hc, hcZ⟩ : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ J ∩ {s | Q s ≤ 0}, c ≤ B s := by
    rcases (J ∩ {s | Q s ≤ 0}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨s₀, hs₀, hmin⟩ := hZ.exists_isMinOn hne hB.continuousOn
      refine ⟨B s₀, lt_of_le_of_ne (h s₀ hs₀.1).1 fun h0 => ?_, fun s hs => hmin hs⟩
      exact absurd ((h s₀ hs₀.1).2 h0.symm) (not_lt.2 hs₀.2)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ J, |Q s| ≤ M := by
    obtain ⟨M, hM⟩ := hJ.exists_bound_of_continuousOn hQ.continuousOn
    exact ⟨M, fun s hs => by simpa using hM s hs⟩
  refine ⟨min 1 (c / (|M| + 1)), lt_min one_pos (by positivity), min_le_left _ _,
    fun s hs t ht0 ht => ?_⟩
  have ht1 : t < 1 := ht.trans_le (min_le_left _ _)
  have ht2 : t * (|M| + 1) < c := (lt_div_iff₀ (by positivity)).1 (ht.trans_le (min_le_right _ _))
  have hcos : 1 / 2 ≤ Real.cos t := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hsin0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])
  have hsin : Real.sin t ≤ t := Real.sin_le ht0.le
  obtain ⟨h1, h2⟩ := h s hs
  unfold lightF
  by_cases hq : Q s ≤ 0
  · have hb := hcZ s ⟨hs, hq⟩
    have hqM : -(|M|) ≤ Q s := by linarith [neg_abs_le (Q s), hM s hs, le_abs_self M]
    nlinarith [abs_nonneg M, mul_nonneg (sub_nonneg.2 hcos) h1,
      mul_nonneg hsin0.le (by linarith : 0 ≤ Q s + |M|),
      mul_nonneg (sub_nonneg.2 hsin) (abs_nonneg M)]
  · push Not at hq
    have : 0 ≤ 2 * Real.cos t * B s := by positivity
    have : 0 < Real.sin t * Q s := mul_pos hsin0 hq
    linarith

/-- Over `B < 0`, `F > 0` persists upwards. -/
theorem lightF_pos_up {s t t' : ℝ} (hBs : B s < 0) (ht0 : 0 < t) (htt : t ≤ t')
    (ht' : t' < Real.pi / 2) (h : 0 < lightF B Q s t) : 0 < lightF B Q s t' := by
  have h1 : Real.cos t' ≤ Real.cos t :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht0.le (by linarith [Real.pi_pos]) htt
  have h2 : Real.sin t ≤ Real.sin t' := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht'.le htt
  have h3 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h4 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  unfold lightF at *
  have hq : 0 < Q s := by
    by_contra hq
    push Not at hq
    nlinarith [mul_neg_of_pos_of_neg h3 hBs, mul_nonneg h4.le (neg_nonneg.2 hq)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hBs.le),
    mul_nonneg (sub_nonneg.2 h2) hq.le]

/-- Over `B < 0`, `F < 0` persists downwards. -/
theorem lightF_neg_down {s t t' : ℝ} (hBs : B s < 0) (ht0 : 0 < t') (htt : t' ≤ t)
    (ht' : t < Real.pi / 2) (h : lightF B Q s t < 0) : lightF B Q s t' < 0 := by
  have h1 : Real.cos t ≤ Real.cos t' :=
    Real.cos_le_cos_of_nonneg_of_le_pi ht0.le (by linarith [Real.pi_pos]) htt
  have h2 : Real.sin t' ≤ Real.sin t := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht'.le htt
  have h3 : 0 < Real.cos t' := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h4 : 0 < Real.sin t' := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  unfold lightF at *
  by_cases hq : 0 < Q s
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 hBs.le),
      mul_nonneg (sub_nonneg.2 h2) hq.le]
  · push Not at hq
    nlinarith [mul_neg_of_pos_of_neg h3 hBs, mul_nonneg h4.le (neg_nonneg.2 hq)]

/-- **The profile of degree `2`**: `B`, `Q` continuous and `1`-periodic, `B > 0` on `]a, b[`, `B < 0`
on `]b, a + 1[`, and `Q > 0` at the two zeros `a`, `b` of `B`. -/
structure TwoZeros (B Q : ℝ → ℝ) (a b : ℝ) : Prop where
  contB : Continuous B
  contQ : Continuous Q
  perB : ∀ s (n : ℤ), B (s + n) = B s
  perQ : ∀ s (n : ℤ), Q (s + n) = Q s
  lt : a < b
  lt' : b < a + 1
  zero_a : B a = 0
  zero_b : B b = 0
  pos : ∀ s ∈ Ioo a b, 0 < B s
  neg : ∀ s ∈ Ioo b (a + 1), B s < 0
  Q_a : 0 < Q a
  Q_b : 0 < Q b

/-- A connected `K` in the strip `0 < t < δ`, inside `{R}`, which meets every `ℤ`-orbit of a point
of `{R}` of small height. -/
def PlaneGerm (R : ℝ → ℝ → Prop) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : Set (ℝ × ℝ), IsConnected K ∧
    (∀ p ∈ K, 0 < p.2 ∧ p.2 < δ ∧ R p.1 p.2) ∧
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ s t, 0 < t → t < δ₁ → R s t → ∃ n : ℤ, (s + n, t) ∈ K

theorem exists_int_add_mem (a s : ℝ) : ∃ n : ℤ, s + n ∈ Ico a (a + 1) := by
  refine ⟨-⌊s - a⌋, ?_⟩
  have h1 := Int.floor_le (s - a)
  have h2 := Int.lt_floor_add_one (s - a)
  push_cast
  constructor <;> linarith

theorem isPreconnected_vert (s : ℝ) (I : Set ℝ) (hI : IsPreconnected I) :
    IsPreconnected (Prod.mk s '' I) :=
  hI.image _ (by fun_prop)

theorem isPreconnected_horiz (t : ℝ) (I : Set ℝ) (hI : IsPreconnected I) :
    IsPreconnected ((fun s => (s, t)) '' I) :=
  hI.image _ (by fun_prop)

/-- **The de Sitter side in the plane**: over `B ≥ 0` and near the zeros the points `F > 0` of small
height are joined at a fixed height, over `B < 0` by going up first. -/
theorem TwoZeros.planeGerm_pos {a b : ℝ} (h : TwoZeros B Q a b) :
    PlaneGerm fun s t => 0 < lightF B Q s t := by
  intro δ hδ
  have hFc := continuous_lightF h.contB h.contQ
  have hsgn : ∀ s ∈ Icc a b, 0 ≤ B s ∧ (B s = 0 → 0 < Q s) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h1 | h1
    · rw [← h1]; exact ⟨h.zero_a.ge, fun _ => h.Q_a⟩
    rcases eq_or_lt_of_le hs.2 with h2 | h2
    · rw [h2]; exact ⟨h.zero_b.ge, fun _ => h.Q_b⟩
    · have := h.pos s ⟨h1, h2⟩
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  obtain ⟨h₀, hh0, hh1, hpos⟩ := exists_ht_pos h.contB h.contQ isCompact_Icc hsgn
  -- the height of the horizontal segment
  set η := min h₀ δ / 2 with hη
  have hm : 0 < min h₀ δ := lt_min hh0 hδ
  have hη0 : 0 < η := by positivity
  have hηh : η < h₀ := by linarith [min_le_left h₀ δ]
  have hηδ : η < δ := by linarith [min_le_right h₀ δ]
  have hηπ : η < Real.pi / 2 := by linarith [Real.pi_gt_three]
  -- it overhangs the two zeros
  obtain ⟨ε, hε, hε4, hεa, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * ε ≤ a + 1 - b ∧ (∀ s, |s - a| ≤ ε → 0 < lightF B Q s η) ∧
      ∀ s, |s - b| ≤ ε → 0 < lightF B Q s η := by
    have hc : Continuous fun s => lightF B Q s η := by
      have h1 := h.contB
      have h2 := h.contQ
      unfold lightF
      fun_prop
    have ha := (isOpen_lt continuous_const hc).mem_nhds (hpos a ⟨le_rfl, h.lt.le⟩ η hη0 hηh)
    have hb := (isOpen_lt continuous_const hc).mem_nhds (hpos b ⟨h.lt.le, le_rfl⟩ η hη0 hηh)
    obtain ⟨ε₁, h1, h1'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ha
    obtain ⟨ε₂, h2, h2'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hb
    have hlt := h.lt'
    refine ⟨min (min ε₁ ε₂) ((a + 1 - b) / 4), lt_min (lt_min h1 h2) (by linarith), ?_, fun s hs => ?_,
      fun s hs => ?_⟩
    · linarith [min_le_right (min ε₁ ε₂) ((a + 1 - b) / 4)]
    · refine h1' ?_
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hs.trans ((min_le_left _ _).trans (min_le_left _ _))
    · refine h2' ?_
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hseg : ∀ s ∈ Icc (a - ε) (b + ε), 0 < lightF B Q s η := by
    intro s hs
    rcases le_or_gt s a with h1 | h1
    · exact hεa s (abs_le.2 ⟨by linarith [hs.1], by linarith⟩)
    rcases le_or_gt b s with h2 | h2
    · exact hεb s (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩)
    · exact hpos s ⟨h1.le, h2.le⟩ η hη0 hηh
  -- off the overhang `F < 0` at small height
  obtain ⟨h₁, hh1', -, hneg⟩ := exists_ht_pos (B := fun s => -B s) (Q := fun s => -Q s)
    h.contB.neg h.contQ.neg (isCompact_Icc (a := b + ε) (b := a + 1 - ε)) (by
      intro s hs
      have := h.neg s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨by linarith, fun h0 => by linarith⟩)
  have hper : ∀ s t (n : ℤ), lightF B Q (s + n) t = lightF B Q s t := fun s t n => by
    simp only [lightF, h.perB, h.perQ]
  set K : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (a - ε) (b + ε) ∧ 0 < p.2 ∧ p.2 ≤ η ∧
    0 < lightF B Q p.1 p.2} with hK
  have haI : a ∈ Icc (a - ε) (b + ε) := ⟨by linarith, by linarith [h.lt]⟩
  have hx₀ : (a, η) ∈ K := ⟨haI, hη0, le_rfl, hseg a haI⟩
  refine ⟨K, ⟨⟨_, hx₀⟩, isPreconnected_of_forall (a, η) ?_⟩,
    fun p hp => ⟨hp.2.1, hp.2.2.1.trans_lt hηδ, hp.2.2.2⟩, min η h₁, lt_min hη0 hh1', ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, ht0, htη, hF⟩
    have hup : ∀ t' ∈ Icc t η, 0 < lightF B Q s t' := by
      intro t' ht'
      by_cases hsB : B s < 0
      · exact lightF_pos_up hsB ht0 ht'.1 (by linarith [ht'.2]) hF
      · push Not at hsB
        have hsab : s ∈ Icc a b := by
          constructor
          · by_contra hlt
            push Not at hlt
            have hn := h.neg (s + (1 : ℤ)) ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
            rw [h.perB] at hn; linarith
          · by_contra hlt
            push Not at hlt
            have hn := h.neg s ⟨hlt, by linarith [hs.2]⟩
            linarith
        exact hpos s hsab t' (ht0.trans_le ht'.1) (ht'.2.trans_lt hηh)
    refine ⟨Prod.mk s '' Icc t η ∪ (fun s => (s, η)) '' Icc (a - ε) (b + ε), ?_, Or.inr ⟨a, haI, rfl⟩,
      Or.inl ⟨t, ⟨le_rfl, htη⟩, rfl⟩, ?_⟩
    · rintro _ (⟨t', ht', rfl⟩ | ⟨s', hs', rfl⟩)
      · exact ⟨hs, ht0.trans_le ht'.1, ht'.2, hup t' ht'⟩
      · exact ⟨hs', hη0, le_rfl, hseg s' hs'⟩
    · exact (isPreconnected_vert s _ isPreconnected_Icc).union (s, η) ⟨η, ⟨htη, le_rfl⟩, rfl⟩
        ⟨s, hs, rfl⟩ (isPreconnected_horiz η _ isPreconnected_Icc)
  · intro s t ht0 ht hF
    obtain ⟨n, hn⟩ := exists_int_add_mem (a - ε) s
    refine ⟨n, ⟨hn.1, ?_⟩, ht0, (ht.trans_le (min_le_left _ _)).le, by rw [hper]; exact hF⟩
    by_contra hlt
    push Not at hlt
    have := hneg (s + n) ⟨hlt.le, by linarith [hn.2]⟩ t ht0 (ht.trans_le (min_le_right _ _))
    have hF' := hF
    rw [← hper s t n] at hF'
    unfold lightF at this hF'
    linarith

/-- **The hyperbolic side in the plane**: the points `F < 0` of small height lie over the one
interval `B < 0`, and are joined by going down first. -/
theorem TwoZeros.planeGerm_neg {a b : ℝ} (h : TwoZeros B Q a b) :
    PlaneGerm fun s t => lightF B Q s t < 0 := by
  intro δ hδ
  have hlt := h.lt'
  have hsgn : ∀ s ∈ Icc a b, 0 ≤ B s ∧ (B s = 0 → 0 < Q s) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h1 | h1
    · rw [← h1]; exact ⟨h.zero_a.ge, fun _ => h.Q_a⟩
    rcases eq_or_lt_of_le hs.2 with h2 | h2
    · rw [h2]; exact ⟨h.zero_b.ge, fun _ => h.Q_b⟩
    · have := h.pos s ⟨h1, h2⟩
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  obtain ⟨h₀, hh0, hh1, hpos⟩ := exists_ht_pos h.contB h.contQ isCompact_Icc hsgn
  have hnegJ : ∀ {u v : ℝ}, b < u → v < a + 1 → ∃ k : ℝ, 0 < k ∧ ∀ s ∈ Icc u v, ∀ t, 0 < t → t < k →
      lightF B Q s t < 0 := by
    intro u v hu hv
    obtain ⟨k, hk, -, hk'⟩ := exists_ht_pos (B := fun s => -B s) (Q := fun s => -Q s)
      h.contB.neg h.contQ.neg (isCompact_Icc (a := u) (b := v)) (by
        intro s hs
        have := h.neg s ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨by linarith, fun h0 => by linarith⟩)
    refine ⟨k, hk, fun s hs t ht0 ht => ?_⟩
    have := hk' s hs t ht0 ht
    unfold lightF at this ⊢
    linarith
  have hper : ∀ s t (n : ℤ), lightF B Q (s + n) t = lightF B Q s t := fun s t n => by
    simp only [lightF, h.perB, h.perQ]
  set η := min h₀ δ / 2 with hη
  have hm : 0 < min h₀ δ := lt_min hh0 hδ
  have hη0 : 0 < η := by positivity
  have hηh : η < h₀ := by linarith [min_le_left h₀ δ]
  have hηδ : η < δ := by linarith [min_le_right h₀ δ]
  have hηπ : η < Real.pi / 2 := by linarith [Real.pi_gt_three]
  set m := (b + (a + 1)) / 2 with hm'
  have hmI : m ∈ Ioo b (a + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨k₀, hk₀, hkm⟩ := hnegJ hmI.1 hmI.2
  set t₀ := min η (k₀ / 2) with ht₀
  have ht₀0 : 0 < t₀ := lt_min hη0 (by linarith)
  have hF₀ : lightF B Q m t₀ < 0 :=
    hkm m ⟨le_rfl, le_rfl⟩ t₀ ht₀0 (by linarith [min_le_right η (k₀ / 2)])
  set K : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo b (a + 1) ∧ 0 < p.2 ∧ p.2 ≤ η ∧ lightF B Q p.1 p.2 < 0}
    with hK
  have hx₀ : (m, t₀) ∈ K := ⟨hmI, ht₀0, min_le_left _ _, hF₀⟩
  refine ⟨K, ⟨⟨_, hx₀⟩, isPreconnected_of_forall (m, t₀) ?_⟩,
    fun p hp => ⟨hp.2.1, hp.2.2.1.trans_lt hηδ, hp.2.2.2⟩, η, hη0, ?_⟩
  · rintro ⟨s, t⟩ ⟨hs, ht0, htη, hF⟩
    simp only at hs ht0 htη hF
    obtain ⟨k, hk, hks⟩ := hnegJ (u := min s m) (v := max s m) (lt_min hs.1 hmI.1)
      (max_lt hs.2 hmI.2)
    set r := min (min t t₀) (k / 2) with hr
    have hr0 : 0 < r := lt_min (lt_min ht0 ht₀0) (by linarith)
    have hrt : r ≤ t := (min_le_left _ _).trans (min_le_left _ _)
    have hrt₀ : r ≤ t₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hrk : r < k := by linarith [min_le_right (min t t₀) (k / 2)]
    have hv : ∀ {s' t'' : ℝ}, s' ∈ Ioo b (a + 1) → t'' ≤ η → lightF B Q s' t'' < 0 →
        Prod.mk s' '' Icc r t'' ⊆ K := by
      rintro s' t'' hs' ht'' hF' _ ⟨t', ht', rfl⟩
      exact ⟨hs', hr0.trans_le ht'.1, ht'.2.trans ht'',
        lightF_neg_down (h.neg s' hs') (hr0.trans_le ht'.1) ht'.2 (by linarith) hF'⟩
    refine ⟨Prod.mk m '' Icc r t₀ ∪ ((fun s' => (s', r)) '' Icc (min s m) (max s m) ∪
      Prod.mk s '' Icc r t), ?_, Or.inl ⟨t₀, ⟨hrt₀, le_rfl⟩, rfl⟩,
      Or.inr (Or.inr ⟨t, ⟨hrt, le_rfl⟩, rfl⟩), ?_⟩
    · refine union_subset (hv hmI (min_le_left _ _) hF₀) (union_subset ?_ (hv hs htη hF))
      rintro _ ⟨s', hs', rfl⟩
      exact ⟨⟨(lt_min hs.1 hmI.1).trans_le hs'.1, hs'.2.trans_lt (max_lt hs.2 hmI.2)⟩, hr0,
        hrt.trans htη, hks s' hs' r hr0 hrk⟩
    · exact (isPreconnected_vert m _ isPreconnected_Icc).union (m, r) ⟨r, ⟨le_rfl, hrt₀⟩, rfl⟩
        (Or.inl ⟨m, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩)
        ((isPreconnected_horiz r _ isPreconnected_Icc).union (s, r)
          ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ⟨r, ⟨le_rfl, hrt⟩, rfl⟩
          (isPreconnected_vert s _ isPreconnected_Icc))
  · intro s t ht0 ht hF
    obtain ⟨n, hn⟩ := exists_int_add_mem a s
    refine ⟨n, ⟨?_, hn.2⟩, ht0, ht.le, by rw [hper]; exact hF⟩
    by_contra hle
    push Not at hle
    have := hpos (s + n) ⟨hn.1, hle⟩ t ht0 (ht.trans hηh)
    rw [hper] at this
    linarith

/-- **Degree `0`, one sign**: if `B > 0` everywhere, `F > 0` at every small height. -/
theorem exists_ht_pos_of_pos (hB : Continuous B) (hQ : Continuous Q)
    (perB : ∀ s (n : ℤ), B (s + n) = B s) (perQ : ∀ s (n : ℤ), Q (s + n) = Q s)
    (h : ∀ s, 0 < B s) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ s t, 0 < t → t < h₀ → 0 < lightF B Q s t := by
  obtain ⟨h₀, hh0, -, hpos⟩ := exists_ht_pos hB hQ (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    fun s _ => ⟨(h s).le, fun h0 => absurd h0 (h s).ne'⟩
  refine ⟨h₀, hh0, fun s t ht0 ht => ?_⟩
  obtain ⟨n, hn⟩ := exists_int_add_mem 0 s
  have := hpos (s + n) ⟨hn.1, by linarith [hn.2]⟩ t ht0 ht
  simpa only [lightF, perB, perQ] using this

/-- **Degree `0`, the other sign**: if `B < 0` everywhere, `F < 0` at every small height. -/
theorem exists_ht_neg_of_neg (hB : Continuous B) (hQ : Continuous Q)
    (perB : ∀ s (n : ℤ), B (s + n) = B s) (perQ : ∀ s (n : ℤ), Q (s + n) = Q s)
    (h : ∀ s, B s < 0) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ s t, 0 < t → t < h₀ → lightF B Q s t < 0 := by
  obtain ⟨h₀, hh0, hpos⟩ := exists_ht_pos_of_pos (B := fun s => -B s) (Q := fun s => -Q s) hB.neg
    hQ.neg (fun s n => by simp only [perB]) (fun s n => by simp only [perQ])
    fun s => neg_pos.2 (h s)
  refine ⟨h₀, hh0, fun s t ht0 ht => ?_⟩
  have := hpos s t ht0 ht
  unfold lightF at this ⊢
  linarith

/-- If `R` holds at every small height, it has a connected germ (a strip). -/
theorem planeGerm_of_forall {R : ℝ → ℝ → Prop} {h₀ : ℝ} (hh0 : 0 < h₀)
    (h : ∀ s t, 0 < t → t < h₀ → R s t) : PlaneGerm R := by
  intro δ hδ
  have hm : 0 < min h₀ δ := lt_min hh0 hδ
  refine ⟨univ ×ˢ Ioo 0 (min h₀ δ), ⟨⟨(0, min h₀ δ / 2), trivial, by positivity, by
    show min h₀ δ / 2 < min h₀ δ; linarith⟩, isPreconnected_univ.prod isPreconnected_Ioo⟩,
    fun p hp => ⟨hp.2.1, hp.2.2.trans_le (min_le_right _ _),
      h _ _ hp.2.1 (hp.2.2.trans_le (min_le_left _ _))⟩, _, hm,
    fun s t ht0 ht _ => ⟨0, trivial, ht0, ht⟩⟩

/-- **Two zeros in a period, with a change of sign at each, give the profile of degree `2`.** -/
theorem exists_twoZeros (hB : Continuous B) (hQ : Continuous Q)
    (perB : ∀ s (n : ℤ), B (s + n) = B s) (perQ : ∀ s (n : ℤ), Q (s + n) = Q s)
    (hZ : {z ∈ Ico (0 : ℝ) 1 | B z = 0}.ncard = 2) (hQ0 : ∀ z, B z = 0 → 0 < Q z)
    (hsw : ∃ η : ℝ, 0 < η ∧ ∀ z, B z = 0 →
      (∀ u, 0 < u → u ≤ η → 0 < B (z + u) ∧ B (z - u) < 0) ∨
      (∀ u, 0 < u → u ≤ η → B (z + u) < 0 ∧ 0 < B (z - u))) :
    ∃ a b, TwoZeros B Q a b := by
  obtain ⟨x, y, hxy, hZe⟩ := Set.ncard_eq_two.1 hZ
  -- order the two zeros
  obtain ⟨z₁, z₂, h12, hZ'⟩ : ∃ z₁ z₂ : ℝ, z₁ < z₂ ∧ {z ∈ Ico (0 : ℝ) 1 | B z = 0} = {z₁, z₂} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, hZe⟩
    · exact ⟨y, x, h, by rw [hZe, pair_comm]⟩
  have hz₁ : z₁ ∈ {z ∈ Ico (0 : ℝ) 1 | B z = 0} := by rw [hZ']; exact mem_insert _ _
  have hz₂ : z₂ ∈ {z ∈ Ico (0 : ℝ) 1 | B z = 0} := by rw [hZ']; exact mem_insert_of_mem _ rfl
  have hzero : ∀ s ∈ Ico (0 : ℝ) 1, B s = 0 → s = z₁ ∨ s = z₂ := fun s hs h0 => by
    have : s ∈ {z ∈ Ico (0 : ℝ) 1 | B z = 0} := ⟨hs, h0⟩
    rw [hZ'] at this; exact this
  have hz₁' : B (z₁ + 1) = 0 := by have := perB z₁ 1; push_cast at this; rw [this]; exact hz₁.2
  have hI₁ : ∀ s ∈ Ioo z₁ z₂, B s ≠ 0 := fun s hs h0 => by
    rcases hzero s ⟨by linarith [hz₁.1.1, hs.1], by linarith [hz₂.1.2, hs.2]⟩ h0 with h | h
    · linarith [hs.1]
    · linarith [hs.2]
  have hI₂ : ∀ s ∈ Ioo z₂ (z₁ + 1), B s ≠ 0 := fun s hs h0 => by
    rcases lt_or_ge s 1 with h1 | h1
    · rcases hzero s ⟨by linarith [hz₂.1.1, hs.1], h1⟩ h0 with h | h
      · linarith [hs.1]
      · linarith [hs.1]
    · have h2 : B (s - 1) = 0 := by
        have := perB (s - 1) 1; push_cast at this; rw [sub_add_cancel] at this; rw [← this]; exact h0
      rcases hzero (s - 1) ⟨by linarith, by linarith [hs.2, hz₁.1.2]⟩ h2 with h | h
      · linarith [hs.2]
      · linarith [hs.2]
  -- constant sign on each interval
  have hconst : ∀ {u v : ℝ}, (∀ s ∈ Ioo u v, B s ≠ 0) →
      (∀ s ∈ Ioo u v, 0 < B s) ∨ (∀ s ∈ Ioo u v, B s < 0) := by
    intro u v hne
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨s, hs, h1⟩, ⟨s', hs', h2⟩⟩ := hcon
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Ioo.intermediate_value hs hs' hB.continuousOn ⟨h1, h2⟩
    exact hne c hc hc0
  have hz₂1 : z₂ < z₁ + 1 := by linarith [hz₁.1.1, hz₂.1.2]
  obtain ⟨η, hη, hsw⟩ := hsw
  set u := min η (min ((z₂ - z₁) / 2) ((z₁ + 1 - z₂) / 2)) with hu
  have hu0 : 0 < u := lt_min hη (lt_min (by linarith) (by linarith))
  have hu1 : u ≤ (z₂ - z₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hu2 : u ≤ (z₁ + 1 - z₂) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr : z₂ + u ∈ Ioo z₂ (z₁ + 1) := ⟨by linarith, by linarith⟩
  have hl : z₂ - u ∈ Ioo z₁ z₂ := ⟨by linarith, by linarith⟩
  rcases hsw z₂ hz₂.2 with h | h
  · obtain ⟨h1, h2⟩ := h u hu0 (min_le_left _ _)
    refine ⟨z₂, z₁ + 1, hB, hQ, perB, perQ, hz₂1, by linarith, hz₂.2, hz₁',
      (hconst hI₂).resolve_right fun h' => absurd h1 (h' _ hr).not_gt, fun s hs => ?_, hQ0 _ hz₂.2,
      hQ0 _ hz₁'⟩
    have h3 := (hconst hI₁).resolve_left fun h' => absurd h2 (h' _ hl).not_gt
    have := h3 (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hp := perB (s - 1) 1; push_cast at hp; rw [sub_add_cancel] at hp; rw [hp]; exact this
  · obtain ⟨h1, h2⟩ := h u hu0 (min_le_left _ _)
    exact ⟨z₁, z₂, hB, hQ, perB, perQ, h12, hz₂1, hz₁.2, hz₂.2,
      (hconst hI₁).resolve_right fun h' => absurd h2 (h' _ hl).not_gt,
      (hconst hI₂).resolve_left fun h' => absurd h1 (h' _ hr).not_gt, hQ0 _ hz₁.2, hQ0 _ hz₂.2⟩

end Plane

/-! ## 2. A light-like cone chart at a point, singular or regular -/

/-- A ray is in `dS²` iff `Q > 0`. -/
theorem region_eq_deSitter_iff {σ : HS 2} :
    HS.region σ = .deSitter ↔ 0 < Causal.Flat.minkQ (σ : 𝕄) := by
  rw [← HS.mem_piece_iff_region]; rfl

/-- A ray is in `ℍ²₊ ∪ ℍ²₋` iff `Q < 0`. -/
theorem region_eq_hypPiece_iff {σ : HS 2} :
    (∃ b, HS.region σ = hypPiece b) ↔ Causal.Flat.minkQ (σ : 𝕄) < 0 := by
  constructor
  · rintro ⟨b, hb⟩
    exact minkQ_lt_zero_of_mem_hypPiece (HS.mem_piece_iff_region.2 hb)
  · intro h
    have hm := HS.mem_piece_region σ
    cases hr : HS.region σ <;> rw [hr] at hm
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
    · exact absurd h (not_lt.2 (show 0 < Causal.Flat.minkQ (σ : 𝕄) from hm).le)
    · exact absurd h (by rw [hm.1]; exact lt_irrefl 0)
    · exact absurd h (by rw [hm.1]; exact lt_irrefl 0)

section Reading

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- `ℍ²(Σ) = ℍ²₊(Σ) ∪ ℍ²₋(Σ)`, both signs together. -/
def hypAll (A : SingularHSStructure M) : Set M := A.hypPart true ∪ A.hypPart false

/-- **A light-like cone chart at `x`** (`x` singular or regular): a homeomorphism `φ` from a
neighbourhood of `x` onto an open subset of `𝔢(L)`, `φ x = p̄`, `p` light-like, `x` a photon, such
that the points of `φ.source` at a height in `]0, π[` are regular and read, up to `SO₀(1,2)`, as the
point `arcPt p w(s) t`. -/
structure LightChart (A : SingularHSStructure M) (x : M) {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)) : Prop where
  null : Causal.Flat.minkQ (C.pt : 𝕄) = 0
  mem_source : x ∈ φ.source
  ht_eq : BiSusp.ht (φ x) = 0
  photon : x ∈ A.photonPart
  reads : ∀ y ∈ φ.source, ∀ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), 0 < (t : ℝ) → (t : ℝ) < Real.pi →
    φ y = BiSusp.mk (Δ.E s) t →
      y ∈ A.regPiece (HS.region (arcPt C.pt (Δ.vlift s) t))

/-- Every chart of `𝔢(L)` reads `[E s, t]` in the piece of `arcPt p w(s) t`. -/
theorem region_suspAtlas {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    {s : ℝ} {t : Icc (0 : ℝ) Real.pi} (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi)
    {e : OpenPartialHomeomorph (BiSusp L) (HS 2)} (he : e ∈ Δ.suspAtlas)
    (hq : BiSusp.mk (Δ.E s) t ∈ e.source) :
    HS.region (e (BiSusp.mk (Δ.E s) t)) = HS.region (arcPt C.pt (Δ.vlift s) t) := by
  obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he
    (ŝ := fun _ => s) continuous_const (τ := fun _ => t) ht0 htπ hq
  rw [hg.self_of_nhds, HS.region_smul]

/-- **A singular photon has a light-like cone chart**: the chart of its link. -/
theorem exists_lightChart_of_isApexLink {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (h : A.IsApexLink x C) (hph : x ∈ A.photonPart) :
    ∃ (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)), LightChart A x Δ φ := by
  have hp := h.mem_photonPart_iff_minkQ.1 hph
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := id h
  refine ⟨Δ, φ, hp, hxφ, h0, hph, fun y hy s t ht0 htπ hφy => ?_⟩
  have hnp : φ y ∉ BiSusp.poles L := by
    rw [hφy, BiSusp.notMem_poles_iff, BiSusp.ht_mk]; exact ⟨ht0, htπ⟩
  have hys : y ∉ A.sing := fun hs => hnp ((hφ.1 y hy).2 hs)
  obtain ⟨e, he, hye⟩ := A.exists_chart hys
  obtain ⟨e', he', hye'⟩ := mem_support.1
    (show φ y ∈ support Δ.suspAtlas by rw [Δ.support_suspAtlas]; exact hnp)
  obtain ⟨g, hg⟩ := hφ.2 y hy hys e he hye e' he' hye'
  rw [A.mem_regPiece_iff_region he hye, ← HS.region_smul g, ← hg.self_of_nhds]
  rw [hφy] at hye' ⊢
  exact region_suspAtlas Δ ht0 htπ he' hye'

/-- **A regular photon has a light-like cone chart**, through the regular link `ℓ(p)`, whose
suspension is `HS²` (`GX.GammaLinkCircle.DevData.regular_susp`). -/
theorem exists_lightChart_of_regular {x : M} (hx : x ∉ A.sing) (hph : x ∈ A.photonPart) :
    ∃ (p : HS 2) (Δ : (GammaLinkCircle.regular p).DevData)
      (φ : OpenPartialHomeomorph M (BiSusp (Link p))), LightChart A x Δ φ := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  have hp : Causal.Flat.minkQ ((e x : HS 2) : 𝕄) = 0 :=
    (HS.minkQ_eq_zero_iff_mem_bd _).2 ((SingularHSStructure.mem_photonPart_iff_of_notMem_sing hx).1
      hph e he hxe)
  obtain ⟨Δ⟩ := (GammaLinkCircle.regular (e x)).nonempty_devData
  haveI := (GammaLinkCircle.regular (e x)).nonempty
  obtain ⟨F, hFN, -, hF⟩ := Δ.regular_susp
  have hval : ∀ y, (e.trans F.symm.toOpenPartialHomeomorph) y = F.symm (e y) := fun y => rfl
  refine ⟨e x, Δ, e.trans F.symm.toOpenPartialHomeomorph, hp, ?_, ?_, hph,
    fun y hy s t ht0 htπ hφy => ?_⟩
  · simpa using hxe
  · rw [hval, show F.symm (e x) = BiSusp.north (Link (e x)) from (F.symm_apply_eq).2 hFN.symm]; rfl
  · have hye : y ∈ e.source := by simpa using hy
    rw [hval, Homeomorph.symm_apply_eq] at hφy
    have hnp : BiSusp.mk (Δ.E s) t ∉ BiSusp.poles (Link (e x)) := by
      rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]; exact ⟨ht0, htπ⟩
    obtain ⟨χ, hχ, hq⟩ := mem_support.1
      (show BiSusp.mk (Δ.E s) t ∈ support Δ.suspAtlas by rw [Δ.support_suspAtlas]; exact hnp)
    obtain ⟨g, hg⟩ := hF χ hχ _ hq
    rw [A.mem_regPiece_iff_region he hye, hφy, hg.self_of_nhds, HS.region_smul]
    exact region_suspAtlas Δ ht0 htπ hχ hq

namespace LightChart

variable {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
  {φ : OpenPartialHomeomorph M (BiSusp L)}

/-- The sign of `Q(arcPt p w(s) t)` is that of `F(s, t)`. -/
theorem minkQ_arcPt_eq (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (s : ℝ) {t : ℝ}
    (ht0 : 0 < t) (htπ : t < Real.pi) : ∃ c : ℝ, 0 < c ∧
      Causal.Flat.minkQ ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄) =
        c * lightF Δ.photonB Δ.photonQ s t := by
  have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) t
  refine ⟨‖arcVec C.pt (Δ.vlift s) t‖⁻¹ ^ 2 * Real.sin t,
    mul_pos (by have := norm_pos_iff.2 hv; positivity) (Real.sin_pos_of_pos_of_lt_pi ht0 htπ), ?_⟩
  rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkQ_smul, minkQ_arcVec_of_null hp, ← mul_assoc]
  rfl

variable (h : LightChart A x Δ φ)
include h

theorem mem_dsPart_iff {y : M} (hy : y ∈ φ.source) {s : ℝ} {t : Icc (0 : ℝ) Real.pi}
    (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi) (hφy : φ y = BiSusp.mk (Δ.E s) t) :
    y ∈ A.dsPart ↔ 0 < lightF Δ.photonB Δ.photonQ s t := by
  have hr := h.reads y hy s t ht0 htπ hφy
  have hns := (SingularHSStructure.mem_regPiece_iff.1 hr).1
  obtain ⟨c, hc, hcQ⟩ := minkQ_arcPt_eq Δ h.null s ht0 htπ
  have h1 : y ∈ A.dsPart ↔ y ∈ A.regPiece .deSitter := by
    refine ⟨fun h' => h'.resolve_right fun h' => hns (A.singPiece_subset_sing _ h'), Or.inl⟩
  rw [h1, ← mul_pos_iff_of_pos_left hc, ← hcQ, ← region_eq_deSitter_iff]
  constructor
  · intro h'
    by_contra hne
    exact Set.disjoint_left.1 (A.disjoint_regPiece (Ne.symm hne)) h' hr
  · intro h'; rw [← h']; exact hr

theorem mem_hypAll_iff {y : M} (hy : y ∈ φ.source) {s : ℝ} {t : Icc (0 : ℝ) Real.pi}
    (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi) (hφy : φ y = BiSusp.mk (Δ.E s) t) :
    y ∈ hypAll A ↔ lightF Δ.photonB Δ.photonQ s t < 0 := by
  have hr := h.reads y hy s t ht0 htπ hφy
  have hns := (SingularHSStructure.mem_regPiece_iff.1 hr).1
  obtain ⟨c, hc, hcQ⟩ := minkQ_arcPt_eq Δ h.null s ht0 htπ
  have h1 : y ∈ hypAll A ↔ ∃ b, y ∈ A.regPiece (hypPiece b) := by
    constructor
    · rintro (h' | h')
      · exact ⟨true, h'.resolve_right fun h' => hns (A.singPiece_subset_sing _ h')⟩
      · exact ⟨false, h'.resolve_right fun h' => hns (A.singPiece_subset_sing _ h')⟩
    · rintro ⟨b, h'⟩
      cases b
      · exact Or.inr (Or.inl h')
      · exact Or.inl (Or.inl h')
  have h2 : lightF Δ.photonB Δ.photonQ s t < 0 ↔
      c * lightF Δ.photonB Δ.photonQ s t < 0 := by
    constructor
    · exact fun h' => mul_neg_of_pos_of_neg hc h'
    · intro h'; by_contra hn; push Not at hn; exact absurd h' (not_lt.2 (mul_nonneg hc.le hn))
  rw [h1, h2, ← hcQ, ← region_eq_hypPiece_iff]
  refine exists_congr fun b => ⟨fun h' => ?_, fun h' => by rw [← h']; exact hr⟩
  by_contra hne
  exact Set.disjoint_left.1 (A.disjoint_regPiece (Ne.symm hne)) h' hr

end LightChart

end Reading

/-! ## 3. From the plane to the surface -/

section Germ

variable {X : Type*} [TopologicalSpace X]

/-- **`S` has one connected germ at `x`**: every neighbourhood `V` of `x` contains a connected
(non-empty) subset `K` of `S` which contains all the points of `S` near `x`. In particular any two
points of `S` near `x` are joined in `V ∩ S`, and `x ∈ closure S`. -/
def OneGerm (S : Set X) (x : X) : Prop :=
  ∀ V ∈ 𝓝 x, ∃ K : Set X, IsConnected K ∧ K ⊆ V ∩ S ∧ ∃ V' ∈ 𝓝 x, V' ∩ S ⊆ K

variable {S : Set X} {x : X}

theorem OneGerm.mem_closure (h : OneGerm S x) : x ∈ closure S :=
  mem_closure_iff_nhds.2 fun V hV => by
    obtain ⟨K, hK, hKV, -⟩ := h V hV
    exact hK.nonempty.mono hKV

/-- **One germ, one component**: near `x` all the points of `S` lie in one component of `S`, the only
one having `x` in its closure. -/
theorem OneGerm.exists_component (h : OneGerm S x) :
    ∃ y ∈ S, (∃ V ∈ 𝓝 x, V ∩ S ⊆ connectedComponentIn S y) ∧
      x ∈ closure (connectedComponentIn S y) ∧
      ∀ z ∈ S, x ∈ closure (connectedComponentIn S z) →
        connectedComponentIn S z = connectedComponentIn S y := by
  obtain ⟨K, hK, hKS, V, hV, hVK⟩ := h univ univ_mem
  obtain ⟨y, hy⟩ := hK.nonempty
  have hyS := (hKS hy).2
  have hKC : K ⊆ connectedComponentIn S y :=
    hK.isPreconnected.subset_connectedComponentIn hy fun z hz => (hKS hz).2
  refine ⟨y, hyS, ⟨V, hV, hVK.trans hKC⟩, mem_closure_iff_nhds.2 fun W hW => ?_, fun z _ hz => ?_⟩
  · obtain ⟨w, ⟨hwW, hwV⟩, hwS⟩ := mem_closure_iff_nhds.1 h.mem_closure _ (inter_mem hW hV)
    exact ⟨w, hwW, hKC (hVK ⟨hwV, hwS⟩)⟩
  · obtain ⟨w, hwV, hw⟩ := mem_closure_iff_nhds.1 hz V hV
    have hw' := hKC (hVK ⟨hwV, connectedComponentIn_subset _ _ hw⟩)
    rw [connectedComponentIn_eq hw, connectedComponentIn_eq hw']

/-- A set agreeing with `S` near `x` has one germ at `x` as `S` does. -/
theorem OneGerm.congr {S' : Set X} (h : OneGerm S x) (hS : ∃ V ∈ 𝓝 x, V ∩ S = V ∩ S') :
    OneGerm S' x := by
  obtain ⟨V₀, hV₀, he⟩ := hS
  intro V hV
  obtain ⟨K, hK, hKS, V', hV', hV'K⟩ := h _ (inter_mem hV hV₀)
  refine ⟨K, hK, fun z hz => ?_, _, inter_mem hV' hV₀, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hKS hz
    have : z ∈ V₀ ∩ S' := he ▸ ⟨h2, h3⟩
    exact ⟨h1, this.2⟩
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    have : z ∈ V₀ ∩ S := he ▸ ⟨h2, h3⟩
    exact hV'K ⟨h1, this.2⟩

end Germ

section Transfer

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- The sets `{ht < δ}` form a basis of neighbourhoods of `p̄` in `𝔢(L)`. -/
theorem exists_ht_subset {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L)
    {U : Set (BiSusp L)} (hU : U ∈ 𝓝 (@BiSusp.north L C.nonempty)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧ {q : BiSusp L | BiSusp.ht q < δ} ⊆ U := by
  haveI := C.nonempty
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  have hc : IsCompact (interior U)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have hN : BiSusp.north L ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  rcases (interior U)ᶜ.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, by linarith [Real.pi_gt_three], fun q _ => ?_⟩
    have : interior U = univ := compl_empty_iff.1 he
    exact interior_subset (this ▸ mem_univ q)
  · obtain ⟨q₀, hq₀, hmin⟩ := hc.exists_isMinOn hne BiSusp.continuous_ht.continuousOn
    have hpos : 0 < BiSusp.ht q₀ := by
      refine lt_of_le_of_ne (BiSusp.ht_mem q₀).1 fun h0 => hq₀ ?_
      rw [BiSusp.eq_north_of_ht h0.symm]; exact hN
    refine ⟨min (BiSusp.ht q₀) 1, lt_min hpos one_pos,
      (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]), fun q hq => ?_⟩
    by_contra hqU
    have h1 : BiSusp.ht q₀ ≤ BiSusp.ht q := hmin (fun h => hqU (interior_subset h))
    exact absurd (show BiSusp.ht q < min (BiSusp.ht q₀) 1 from hq)
      (not_lt.2 ((min_le_left _ _).trans h1))

/-- **From the plane to the surface**: a set `S`, read near `x` by a relation `R` of the coordinates
`(s, t)`, has one germ at `x` when `R` has a connected germ in the plane. -/
theorem LightChart.oneGerm {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)} (h : LightChart A x Δ φ)
    {S : Set M} (hxS : x ∉ S) {R : ℝ → ℝ → Prop}
    (hS : ∀ y ∈ φ.source, ∀ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), 0 < (t : ℝ) → (t : ℝ) < Real.pi →
      φ y = BiSusp.mk (Δ.E s) t → (y ∈ S ↔ R s t)) (hR : PlaneGerm R) : OneGerm S x := by
  haveI := C.nonempty
  intro V hV
  have hφx : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h.ht_eq
  obtain ⟨δ, hδ, hδπ, hsub⟩ := exists_ht_subset C (U := φ '' (V ∩ φ.source)) (by
    rw [← hφx]
    exact φ.image_mem_nhds h.mem_source (inter_mem hV (φ.open_source.mem_nhds h.mem_source)))
  obtain ⟨K, hK, hKR, δ₁, hδ₁, hδK⟩ := hR δ hδ
  set G₀ : ℝ × ℝ → BiSusp L := fun p =>
    BiSusp.mk (Δ.E p.1) (projIcc 0 Real.pi Real.pi_pos.le p.2) with hG₀
  have hG₀c : Continuous G₀ := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  have hproj : ∀ {t : ℝ}, 0 < t → t < Real.pi →
      ((projIcc 0 Real.pi Real.pi_pos.le t : Icc (0 : ℝ) Real.pi) : ℝ) = t := fun h0 h1 => by
    rw [projIcc_of_mem _ ⟨h0.le, h1.le⟩]
  have hGK : ∀ p ∈ K, ∃ y ∈ V ∩ φ.source, φ y = G₀ p := fun p hp => by
    obtain ⟨h0, h1, -⟩ := hKR p hp
    refine hsub (show BiSusp.ht (G₀ p) < δ from ?_)
    rw [hG₀, BiSusp.ht_mk, hproj h0 (h1.trans hδπ)]; exact h1
  have hGt : ∀ p ∈ K, G₀ p ∈ φ.target := fun p hp => by
    obtain ⟨y, hy, he⟩ := hGK p hp; rw [← he]; exact φ.map_source hy.2
  refine ⟨(fun p => φ.symm (G₀ p)) '' K, hK.image _ (φ.symm.continuousOn.comp hG₀c.continuousOn
    fun p hp => hGt p hp), ?_, V ∩ (φ.source ∩ φ ⁻¹' {q | BiSusp.ht q < min δ₁ Real.pi}),
    inter_mem hV ((φ.isOpen_inter_preimage
      (isOpen_lt BiSusp.continuous_ht continuous_const)).mem_nhds ⟨h.mem_source, ?_⟩), ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, he⟩ := hGK p hp
    obtain ⟨h0, h1, h2⟩ := hKR p hp
    have hy' : φ.symm (G₀ p) = y := by rw [← he]; exact φ.left_inv hy.2
    show φ.symm (G₀ p) ∈ V ∩ S
    rw [hy']
    have hp' := hproj h0 (h1.trans hδπ)
    exact ⟨hy.1, (hS y hy.2 p.1 _ (by rw [hp']; exact h0) (by rw [hp']; exact h1.trans hδπ) he).2
      (by rw [hp']; exact h2)⟩
  · show BiSusp.ht (φ x) < _
    rw [h.ht_eq]; exact lt_min hδ₁ Real.pi_pos
  · rintro y ⟨⟨-, hy, hyt⟩, hyS⟩
    have hyt' : BiSusp.ht (φ y) < min δ₁ Real.pi := hyt
    obtain ⟨σ, t, hmk⟩ := BiSusp.mk_surjective (φ y)
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    rw [← hmk, BiSusp.ht_mk] at hyt'
    have ht0 : 0 < (t : ℝ) := by
      refine lt_of_le_of_ne t.2.1 fun h0 => hxS ?_
      have : φ y = φ x := by
        rw [hφx]; exact BiSusp.eq_north_of_ht (by rw [← hmk, BiSusp.ht_mk]; exact h0.symm)
      rw [← φ.injOn hy h.mem_source this]; exact hyS
    have htπ := hyt'.trans_le (min_le_right _ _)
    obtain ⟨n, hn⟩ := hδK s t ht0 (hyt'.trans_le (min_le_left _ _))
      ((hS y hy s t ht0 htπ hmk.symm).1 hyS)
    refine ⟨_, hn, ?_⟩
    show φ.symm (BiSusp.mk (Δ.E (s + n)) (projIcc 0 Real.pi Real.pi_pos.le (t : ℝ))) = y
    rw [projIcc_val, Δ.periodic.add_int, hmk, φ.left_inv hy]

end Transfer

/-! ## 4. The profile of a light-like link: degree `2`, cuspidal, extreme BTZ-like -/

section Profile

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Two zeros of `B(p, w(·))` in a period give the profile of degree `2`** (the simple zeros of
`exists_sign_window`; `Q > 0` at a zero, `GX.minkQ_pos_of_minkB_eq_zero`). -/
theorem exists_twoZeros_photon (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (h2 : {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard = 2) :
    ∃ a b, TwoZeros Δ.photonB Δ.photonQ a b := by
  obtain ⟨η, hη, -, hW⟩ := Δ.exists_sign_window hp
  exact exists_twoZeros Δ.continuous_photonB Δ.continuous_photonQ Δ.photonB_add_int
    Δ.photonQ_add_int h2 (fun z hz => minkQ_pos_of_minkB_eq_zero hp hz (Δ.tpMk_vlift_ne z))
    ⟨η, hη, hW⟩

/-- `B(p, w(s))` has the sign of the pairing of `p` with the developed direction. -/
theorem photonB_eq_norm_mul (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (s : ℝ) :
    ∃ c : ℝ, 0 < c ∧ nullPairing C.pt (Δ.d s) = c * Δ.photonB s := by
  have h := nullPairing_dirOf C.pt hp (Δ.tpMk_vlift_ne s)
  rw [Δ.dirOf_vlift] at h
  exact ⟨_, inv_pos.2 (norm_pos_iff.2 (Δ.tpMk_vlift_ne s)), h⟩

/-- The developed directions of a circle of type `t`, for every developing data, lie in the image
read on any oriented lifted pair. -/
theorem d_mem_of_hasType (Δ : C.DevData) {t : LinkType} (hC : C.HasType t) {S : Set (Link C.pt)}
    (hS : ∀ {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {D : ℝ → ℝ} {f : GTilde}, PairType C.pt θ D f t →
      linkCover C.pt θ '' range D = S) (s : ℝ) : Δ.d s ∈ S := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  rcases Δ.isLiftedDev_or hDc hD hf with h | h
  · rw [← hS (hC.pairType hθ h)]; exact ⟨D s, ⟨s, rfl⟩, hD s⟩
  · rw [← hS (hC.pairType hθ h)]; exact ⟨D s, ⟨-s, by simp⟩, hD s⟩

/-- **Cuspidal: `B < 0`**, for every developing data. -/
theorem photonB_neg_of_cuspidal (Δ : C.DevData) {b : Bool} (hC : C.HasType (.cuspidal b)) (s : ℝ) :
    Δ.photonB s < 0 := by
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inl rfl⟩ hC).1
  have hd : Δ.d s ∈ {σ : Link C.pt | nullPairing C.pt σ < 0} := by
    refine d_mem_of_hasType Δ hC (fun {θ D f} h => ?_) s
    cases b
    · have hr := HS.mem_piece_iff_region.2 h.1
      rw [h.2.2.2, iMinus_of_bdMinus hr, lightDomain_hypMinus_eq hr]
    · have hr := HS.mem_piece_iff_region.2 h.1
      rw [h.2.2.2, iPlus_of_bdPlus hr, lightDomain_hypPlus_eq hr]
  obtain ⟨c, hc, he⟩ := photonB_eq_norm_mul Δ hp s
  have hd' : nullPairing C.pt (Δ.d s) < 0 := hd
  rw [he] at hd'
  by_contra hn
  push Not at hn
  exact absurd hd' (not_lt.2 (mul_nonneg hc.le hn))

/-- **Extreme BTZ-like: `B > 0`**, for every developing data. -/
theorem photonB_pos_of_extremeBTZ (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b))
    (s : ℝ) : 0 < Δ.photonB s := by
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
  have hd : Δ.d s ∈ {σ : Link C.pt | 0 < nullPairing C.pt σ} := by
    refine d_mem_of_hasType Δ hC (fun {θ D f} h => ?_) s
    cases b
    · have hr := HS.mem_piece_iff_region.2 h.1
      rw [h.2.2.2, iPlus_of_bdMinus hr, lightDomain_deSitter_eq hp, nullNonneg_sdiff]
    · have hr := HS.mem_piece_iff_region.2 h.1
      rw [h.2.2.2, iMinus_of_bdPlus hr, lightDomain_deSitter_eq hp, nullNonneg_sdiff]
  obtain ⟨c, hc, he⟩ := photonB_eq_norm_mul Δ hp s
  have hd' : 0 < nullPairing C.pt (Δ.d s) := hd
  rw [he] at hd'
  exact (mul_pos_iff_of_pos_left hc).1 hd'

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {Δ : C.DevData}
  {φ : OpenPartialHomeomorph M (BiSusp L)}

theorem notMem_dsPart_of_photon (hx : x ∈ A.photonPart) : x ∉ A.dsPart := fun h => hx (Or.inr h)

theorem notMem_hypAll_of_photon (hx : x ∈ A.photonPart) : x ∉ hypAll A := fun h => hx (Or.inl h)

/-- **The local statement in degree `2`**: at a photon with a light-like cone chart whose
`B(p, w(·))` has two zeros in a period, `dS²(Σ)` and `ℍ²(Σ)` have one germ each. -/
theorem LightChart.germs_of_ncard_two (h : LightChart A x Δ φ)
    (h2 : {z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard = 2) :
    OneGerm A.dsPart x ∧ OneGerm (hypAll A) x := by
  obtain ⟨a, b, hab⟩ := exists_twoZeros_photon Δ h.null h2
  exact ⟨h.oneGerm (notMem_dsPart_of_photon h.photon)
      (fun y hy s t ht0 htπ he => h.mem_dsPart_iff hy ht0 htπ he) hab.planeGerm_pos,
    h.oneGerm (notMem_hypAll_of_photon h.photon)
      (fun y hy s t ht0 htπ he => h.mem_hypAll_iff hy ht0 htπ he) hab.planeGerm_neg⟩

/-- **The local statement in degree `0`**: if `R` holds at every small height, `S` contains a
punctured neighbourhood of `x`. -/
theorem LightChart.punctured (h : LightChart A x Δ φ) {S : Set M} {R : ℝ → ℝ → Prop}
    (hS : ∀ y ∈ φ.source, ∀ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), 0 < (t : ℝ) → (t : ℝ) < Real.pi →
      φ y = BiSusp.mk (Δ.E s) t → (y ∈ S ↔ R s t)) {h₀ : ℝ} (hh0 : 0 < h₀)
    (hR : ∀ s t, 0 < t → t < h₀ → R s t) : ∃ V ∈ 𝓝 x, V \ {x} ⊆ S := by
  haveI := C.nonempty
  refine ⟨φ.source ∩ φ ⁻¹' {q | BiSusp.ht q < min h₀ Real.pi}, (φ.isOpen_inter_preimage
    (isOpen_lt BiSusp.continuous_ht continuous_const)).mem_nhds ⟨h.mem_source, ?_⟩, ?_⟩
  · show BiSusp.ht (φ x) < _
    rw [h.ht_eq]; exact lt_min hh0 Real.pi_pos
  · rintro y ⟨⟨hy, hyt⟩, hyx⟩
    have hyt' : BiSusp.ht (φ y) < min h₀ Real.pi := hyt
    obtain ⟨σ, t, hmk⟩ := BiSusp.mk_surjective (φ y)
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    rw [← hmk, BiSusp.ht_mk] at hyt'
    have ht0 : 0 < (t : ℝ) := by
      refine lt_of_le_of_ne t.2.1 fun h0 => hyx (φ.injOn hy h.mem_source ?_)
      have h1 : BiSusp.ht (φ y) = 0 := by rw [← hmk, BiSusp.ht_mk]; exact h0.symm
      exact (BiSusp.eq_north_of_ht h1).trans (BiSusp.eq_north_of_ht h.ht_eq).symm
    exact (hS y hy s t ht0 (hyt'.trans_le (min_le_right _ _)) hmk.symm).2
      (hR s t ht0 (hyt'.trans_le (min_le_left _ _)))

end Profile

end GX.PhotonSides
