import GX.BBS.HSPosposSurvival

/-!
# The pospos surgery for `λ < −tanh(ζ/4)`: every future `1`-leaf through the cut leaf returns finitely often, then runs to a photon of `regPiece .bdPlus` or has the last twisted label the end `B_ζ u₀` of the exit arc

Research target `T-bbs-pospos-leaf-future` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N60 § 3, N59 § 4): the future half, on the cut leaf, of the sentence of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2169–2171), read on DEC-296's surgered surface
(`GX.PosposCausal.Surf hζ λ`, `u₀ = baseU = [1 : 0]`, `P = PosposGlue.parab λ`). **No label is
marked**: `bbsrem:pospos` claims much more (the past half, the two boundary components, the
causality, the necessity of positivity in `bbsprop:hyphyp`), and which sign of `λ` is the printed
« negative way » (l.2169) is not decided here. 0 `sorry`, standard axioms only.

> But if the surgery is performed in the negative way, with a sufficiently big parabolic
> element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
> foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de
> Sitter region, which is therefore causal. (l.2169–2171)

## Main declarations

Namespace `GX.PosposLeafEnds`. `v_n = (B_ζ⁻¹ P)ⁿ v` is `GX.PosposLeafEnds.labelSeq ζ P v n`.

* **(1) The iterated return** (any `u₀` over `I`, any `P` fixing it):
  `GX.PosposLeafEnds.iterate_leafReturn`: if `P v_k` is off the exit arc for every `k < n`, then
  `ℓpt v →⁺ ℓpt v_n` in the surgered surface (`n = 0` included: `cutLeaf_rel_refl`), by induction on
  `GX.PosposLeaf.leafReturn` and `isoFutLeafRel_trans`.
* **(2) Destruction** (`λ < −tanh(ζ/4)`): `GX.PosposLeafEnds.exists_first_exit`, for **every** `v`,
  a first `n` with `P_λ v_n` on the exit arc. In the frame of `GX.Pospos` (`w = C v`,
  `C = frameC`), `C v_n = (R_{−λ}⁻¹)ⁿ w` (`frameC_labelSeq`) and the exit condition at `v` is
  `R_{−λ}⁻¹ w ∈ E ζ 1` (`GX.PosposLeafEnds.mem_exitArc_parab_iff`): `P_λ = S_ζ R_{−λ}⁻¹` in the
  frame (`frameC_mul_slUpper`) and `S_ζ` sends `E ζ 1 = pt '' [1, e^ζ]` onto `pt '' [e^{−ζ}, 1]`
  (`S_smul_pt`). So the exit at step `k` is `(R_{−λ}⁻¹)^{k+1} w ∈ E ζ 1`, and the `R_{−λ}⁻¹` half of
  `GX.Pospos.destruction_sharp` (at `−λ`, `z₀ = 1`) gives it.
* **(3) The photon end** (any `u₀`, `P`): `GX.PosposLeafEnds.photon_end`: for `v ≠ u₀` with `P v` on
  the exit arc and `P v ≠ B_ζ u₀`, the photon `q = ι₁ (π (P v))` (`bandMap_bandPt_eq`) lies in
  `(surgered).regPiece .bdPlus`, and there is a ray `c : [a, b[ → surgered` with `ℓpt v →⁺ c t`,
  `c t →⁺ c t′` for `t ≤ t′`, `c t ∈ range ι₁` (so off the cut leaf:
  `GX.PosposLeaf.ι₂_ℓV_notMem_range_ι₁`), and `c t → q` as `t → b⁻`.
  `photon_end_mem_closure`: every neighbourhood of `q` contains a `p` with `ℓpt v →⁺ p`.
  Steps: `leaf_to_band` (`leafReturn`'s first arc and twist, without its exit hypothesis, the side
  lemma applied a second time to keep the twisted label below `P v`), `rel_band_leaf` (the leaf over
  `P v` in the band), and **the new lemma** `coe_pairPt_eq` / `tendsto_pairVec` / `tendsto_pairPt`:
  for `t ∈ ]α − 1, α[`, `pairPt (bdPt t) (bdPt α)` is the normalisation of
  `pairVec α t = (cos π(α − t), cos π(α + t), sin π(α + t))` (the label pair vector divided by
  `2 sin π(α − t) > 0`), which is continuous in `t` and equals `bdPt α` at `t = α`: the inverse of
  the label pair extends continuously to the diagonal from below. Also
  `GX.PosposLeafEnds.mem_regPiece_of_isIso` (an HS-isomorphism preserves `regPiece P`).
* **(4) Assembly** `GX.PosposLeafEnds.leafEnds_future` (`λ < −tanh(ζ/4)`, every `v ≠ u₀`): a first
  `n` with `P_λ v_n` on the exit arc, `ℓpt v →⁺ ℓpt v_n`, and either `P_λ v_n = B_ζ u₀` or the leaf
  accumulates on the photon `q = ι₁ (π (P_λ v_n)) ∈ regPiece .bdPlus` (the closure form of (3); the
  monotone leaf ray is stated by `photon_end` only). The other
  end `u₀` of the exit arc is never a twisted label (`twisted_ne_u₀`).
* **(5) Contrast** `GX.PosposLeafEnds.survival_never_exits` (`λ ≥ −tanh(ζ/4)`): the fixed label
  `v = C⁻¹ w` of `GX.Pospos.survival_orbit`, `v ≠ u₀`, with `v_k = v` and `P_λ v_k` off the exit arc
  for every `k`, and a closed causal curve through `ℓpt v` (`exists_ccc_of_fixed`).
* **Instances.** `GX.PosposLeafEnds.leafEnd_one_instance` (`ζ = 1`, `λ = −1 < −tanh(1/4)`,
  `v = [1 : 1]`, `P_{−1} v = [3 : 1]`, which is `pt (1/2)` in the frame, on the exit arc
  `pt '' [e^{−1}, 1]` and not its end `pt e^{−1} = C B₁ u₀`: the first exit is `n = 0`, and the
  photon end `q` is in `regPiece .bdPlus`, approached by the leaf ray);
  `GX.PosposLeafEnds.iterate_one_instance` (the hypothesis of (1) with `n = 1`: `P = parab 5`,
  `v = [10 : 1]`).

## Hypothesis checklist

| roadmap (T-bbs-pospos-leaf-future) | here |
|---|---|
| (1) `v₀ = v`, `v_{k+1} = B_ζ⁻¹ P_λ v_k`, `P_λ v_k ∉ exitArc` for `k < n` ⇒ `ι₂ (ℓV v) →⁺ ι₂ (ℓV v_n)`, any `λ` | ✓ `iterate_leafReturn`, for any `u₀` over `I` and any `P` fixing it (generalised, a stronger statement: not only `baseU`, `parab λ`); `v_n ≠ u₀` returned |
| (2) `λ < −tanh(ζ/4)`, `v ≠ baseU` ⇒ a first `n` with `P_λ v_n ∈ exitArc` | ✓ `exists_first_exit`, for every `v` (stronger: the hypothesis `v ≠ baseU` is not needed) |
| (2) « the exit condition for `v` is `w ∈ E ζ 1` for `w = C v` » | the library's frame gives `R_{−λ}⁻¹ w ∈ E ζ 1` (`mem_exitArc_parab_iff`): `w ∈ E` is the exit condition one step earlier, for the label whose return label is `v`. A fact, not a reading; at a fixed point (`exit_of_fixed`) the two agree |
| (2) « the return is `w ↦ R⁻¹ w`, so `destruction_iff`'s backward half applies » | ✓ `frameC_labelSeq`, and the `(R⁻¹)^m` clause of `destruction_sharp` (the backward direction of `destruction_iff`) |
| (3) `v ≠ baseU`, `P_λ v ∈ exitArc ∖ {baseU, B_ζ baseU}` | ✓ `photon_end`, for any `u₀`, `P` (generalised, a stronger statement); the end `u₀` is excluded automatically (`twisted_ne_u₀`), so only `P v ≠ B_ζ u₀` is assumed |
| (3) `q := i₁ ⟨orbitMk (class of P_λ v), _⟩ ∈ (Surf).regPiece .bdPlus` | ✓ `q = bandMap (bandPt h)`, definitionally that (`bandMap_bandPt_eq`) |
| (3) every neighbourhood of `q` contains `p` with `ι₂ (ℓV v) →⁺ p` | ✓ `photon_end_mem_closure`; `photon_end` gives more: a monotone leaf ray in `range ι₁` converging to `q` |
| (3) the new lemma `pairPt (bdPt t) w → w` as `t →` the angle of `w` from below | ✓ `tendsto_pairPt` (in `𝓝[<] α`), from `coe_pairPt_eq` and `tendsto_pairVec` (in `𝓝 α`, for the continuous extension) |
| (4) either the photon end, or some `P_λ v_n` is an end of the exit arc | ✓ `leafEnds_future`, with the first `n`; the end can only be `B_ζ u₀` |
| (5) `λ ≥ −tanh(ζ/4)`: the fixed label never reaches the exit arc | ✓ `survival_never_exits`, with the CCC through `ℓpt v` |
| instance `ζ = 1`, `λ = −1`, one explicit `v` with its photon end `q ∈ regPiece .bdPlus` | ✓ `leafEnd_one_instance`, `v = [1 : 1]` |
| state in `λ`, do not decide the sign of l.2169 | ✓ not decided |

## SCOPE (disclosed)

* **(a) Readings.** As `GX.BBS.HSPosposLeafReturn` SCOPE (a): the cut leaf is `ℓ = leafOver 1 u₀`,
  the leaves of `𝓕₂` the future `1`-isotropic leaves, and « the future leaf from `x` reaches `y` » is
  the oriented leaf relation `IsoFutLeafRel 1 x y`. « Comes back to the cut leaf finitely often » is
  proved as: `n` returns `ℓpt v →⁺ ℓpt v₁ →⁺ … →⁺ ℓpt v_n`, `n` the first exit, after which the
  leaf ray toward `q` lies in `range ι₁`, which misses the cut leaf. That the leaf meets the cut leaf
  nowhere between two consecutive returns is not stated (as there), and neither is that the maximal
  leaf through `ℓpt v` consists of this chain only.
* **(b) The end.** `q` is an accumulation point of the future leaf (the limit of a monotone leaf ray);
  that `q` is not itself on the leaf, and that the leaf has no other accumulation point than its two ends,
  are not stated here (`GX.PosposLeafClosure.leaf_closure`). When `P_λ v_n = B_ζ u₀` the leaf runs to an apex of the completed surface; that case is not
  treated here.
* **(c) Not here.** The past half (T-bbs-pospos-leaf-past), the ends at the apices, the doubly
  surgered surface (T-bbs-pospos-both), « joins the two boundary components » as printed (the
  region's boundary circles), the causality.
* **(d) Not decided.** Which sign of `λ` is the printed « negative way » (l.2169): every statement is
  in `λ`; the regime of (4) is `λ < −tanh(ζ/4)`.
* **(e) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Nat.find`,
`Real.sin_pos_of_pos_of_lt_pi`, `Real.exp_neg_one_lt_half`, `Ioo_mem_nhdsLT`,
`ContinuousOn.isOpen_inter_preimage`; builds on the strict `GX.BBS.HSPosposSurvival` (and through it
`GX.BBS.HSPosposCausal`, `GX.BBS.HSPosposLeafReturn`, `GX.BBS.HSPosposGlue`,
`GX.BBS.PosposThreshold`, `GX.BBS.PosposReturnMap`, `GX.BBS.HSLabelPair`, `GX.BBS.HSRegions`,
`GX.BBS.HSIsotropicOrient`); lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

local notation "𝕄" => Causal.Minkowski 2

namespace PosposLeafEnds

open PosposGlue PosposLeaf PosposCausal PosposSurvival

/-! ## 0. Generalities -/

/-- An HS-isomorphism carries `regPiece P` into `regPiece P`. -/
theorem mem_regPiece_of_isIso {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {A : SingularHSStructure M} {B : SingularHSStructure N} {φ : OpenPartialHomeomorph M N}
    (hφ : A.IsIso B φ) {x : M} (hx : x ∈ φ.source) {P : HSPiece} (hxr : x ∈ A.regPiece P) :
    φ x ∈ B.regPiece P := by
  obtain ⟨e, he, hxe, hxP⟩ := hxr
  have hxs : x ∉ A.sing := (SingularHSStructure.mem_regPiece_iff.1 ⟨e, he, hxe, hxP⟩).1
  have hφs : φ x ∉ B.sing := by rw [hφ.1 x hx]; exact hxs
  obtain ⟨e', he', hφe'⟩ := B.exists_chart hφs
  obtain ⟨g, hg⟩ := hφ.2 x hx hxs e he hxe e' he' hφe'
  refine ⟨e', he', hφe', ?_⟩
  rw [hg.self_of_nhds]
  exact (HS.smul_mem_piece_iff g).2 hxP

/-! ## 1. The iterated return -/

variable {ζ : ℝ} {u₀ : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2}

/-- **The labels of the iterated return**: `v_n = (B_ζ⁻¹ P)ⁿ v`. -/
def labelSeq (ζ : ℝ) (P : Causal.Flat.lorentz 2) (v : HS.piece 2 .bdPlus) (n : ℕ) :
    HS.piece 2 .bdPlus :=
  ((HS.boost (1 : Fin 2) ζ)⁻¹ * P) ^ n • v

theorem labelSeq_zero (v : HS.piece 2 .bdPlus) : labelSeq ζ P v 0 = v := by
  simp [labelSeq]

theorem labelSeq_succ (v : HS.piece 2 .bdPlus) (n : ℕ) :
    labelSeq ζ P v (n + 1) = (HS.boost (1 : Fin 2) ζ)⁻¹ • P • labelSeq ζ P v n := by
  rw [labelSeq, labelSeq, pow_succ', mul_smul, mul_smul]

theorem ℓV_congr (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {v v' : HS.piece 2 .bdPlus} (h : v = v') (hv : v ≠ u₀) (hv' : v' ≠ u₀) :
    ℓV hζ hu₀ hP v hv = ℓV hζ hu₀ hP v' hv' := by
  subst h; rfl

/-- The future `1`-leaf relation is reflexive at the points of the cut leaf. -/
theorem cutLeaf_rel_refl (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) :
    (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv))
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv)) := by
  set σ := pairPt u₀ v hv.symm
  have hU : ∀ r ∈ Icc (0 : ℝ) 0, isoCurve 1 (σ : HS 2) r ∈ V hζ hu₀ hP := by
    intro r hr
    rw [show r = 0 from le_antisymm hr.2 hr.1, isoCurve_zero]
    exact Or.inl (Or.inr (pairPt_mem_leaf v hv.symm))
  have h := isoFutLeafRel_ι₂ hζ hu₀ hP σ.2 le_rfl hU
  have e : ∀ x : V hζ hu₀ hP, (x : HS 2) = (σ : HS 2) →
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) x =
        Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv) := fun x hx =>
    congrArg _ (Subtype.ext hx)
  have h0 : isoCurve 1 (σ : HS 2) 0 = (σ : HS 2) := isoCurve_zero 1 _
  rw [e ⟨σ, _⟩ rfl, e ⟨isoCurve 1 (σ : HS 2) 0, _⟩ h0] at h
  exact h

/-- **(1) The iterated return**: while the twisted labels `P v_k` stay off the exit arc, the
future `1`-leaf of the surgered surface from `ℓpt v` reaches `ℓpt v_n`. -/
theorem iterate_leafReturn (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) (n : ℕ)
    (hex : ∀ k < n, ((P • labelSeq ζ P v k : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀) :
    ∃ hn : labelSeq ζ P v n ≠ u₀, (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv))
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP _ hn)) := by
  induction n with
  | zero =>
    refine ⟨by rw [labelSeq_zero]; exact hv, ?_⟩
    rw [ℓV_congr hζ hu₀ hP (labelSeq_zero (ζ := ζ) (P := P) v) _ hv]
    exact cutLeaf_rel_refl hζ hu₀ hP hv
  | succ n ih =>
    obtain ⟨hn, hrel⟩ := ih fun k hk => hex k (Nat.lt_succ_of_lt hk)
    have hexn := hex n (Nat.lt_succ_self n)
    refine ⟨by rw [labelSeq_succ]; exact returnLabel_ne hζ.le hu₀ hexn, ?_⟩
    rw [ℓV_congr hζ hu₀ hP (labelSeq_succ (ζ := ζ) (P := P) v n) _ (returnLabel_ne hζ.le hu₀ hexn)]
    exact SingularHSStructure.isoFutLeafRel_trans hrel (leafReturn hζ hu₀ hP hn hexn)

/-! ## 2. Destruction: the first exit -/

/-- **The exit condition in the frame of `GX.Pospos`**: `P_λ u` lies on the exit arc iff
`R_{−λ}⁻¹ C u ∈ E ζ 1`, i.e. iff the frame label of the return label `B_ζ⁻¹ P_λ u` lies in
`E ζ 1 = pt '' [1, e^ζ]`. -/
theorem mem_exitArc_parab_iff (ζ l : ℝ) (u : HS.piece 2 .bdPlus) :
    ((PosposGlue.parab l • u : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ baseU ↔
      (Pospos.R ζ 1 (-l))⁻¹ • frameC • rp1ToBdPlus.symm u ∈ Pospos.E ζ 1 := by
  rw [mem_exitArc_baseU_iff']
  have h1 : frameC • rp1ToBdPlus.symm (PosposGlue.parab l • u) =
      Pospos.S ζ • (Pospos.R ζ 1 (-l))⁻¹ • frameC • rp1ToBdPlus.symm u := by
    conv_lhs => rw [← rp1ToBdPlus.apply_symm_apply u]
    rw [PosposGlue.parab, spinLorentz_smul_bdPlus, Homeomorph.symm_apply_apply, ← mul_smul,
      frameC_mul_slUpper ζ l]
    simp only [mul_smul]
  rw [h1]
  set x := (Pospos.R ζ 1 (-l))⁻¹ • frameC • rp1ToBdPlus.symm u
  constructor
  · rintro ⟨t, ht, he⟩
    have h2 : Pospos.S ζ • Pospos.pt (Real.exp ζ * t) = Pospos.S ζ • x := by
      rw [S_smul_pt, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, he]
    rw [← smul_left_cancel _ h2]
    refine ⟨Real.exp ζ * t, ⟨?_, ?_⟩, rfl⟩
    · have := mul_le_mul_of_nonneg_left ht.1 (Real.exp_pos ζ).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    · rw [mul_one]
      have := mul_le_mul_of_nonneg_left ht.2 (Real.exp_pos ζ).le
      rwa [mul_one] at this
  · rintro ⟨s, hs, hx⟩
    rw [← hx]
    refine ⟨Real.exp (-ζ) * s, ⟨?_, ?_⟩, (S_smul_pt ζ s).symm⟩
    · have := mul_le_mul_of_nonneg_left hs.1 (Real.exp_pos (-ζ)).le
      rwa [mul_one] at this
    · have := mul_le_mul_of_nonneg_left hs.2 (Real.exp_pos (-ζ)).le
      rwa [mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this

/-- The frame labels of the iterated return: `C v_n = (R_{−λ}⁻¹)ⁿ C v`. -/
theorem frameC_labelSeq (ζ l : ℝ) (v : HS.piece 2 .bdPlus) (n : ℕ) :
    frameC • rp1ToBdPlus.symm (labelSeq ζ (PosposGlue.parab l) v n) =
      ((Pospos.R ζ 1 (-l))⁻¹ ^ n) • frameC • rp1ToBdPlus.symm v := by
  induction n with
  | zero => rw [labelSeq_zero, pow_zero, one_smul]
  | succ n ih =>
    rw [labelSeq_succ, returnLabel_rp1, mul_smul, mul_smul, smul_inv_smul, ih, pow_succ',
      mul_smul]

/-- **(2) Destruction**: for `λ < −tanh(ζ/4)`, every label reaches the exit arc, at a first
step `n`. -/
theorem exists_first_exit (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4))
    (v : HS.piece 2 .bdPlus) :
    ∃ n : ℕ, (∀ k < n, ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v k :
        HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU) ∧
      ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v n : HS.piece 2 .bdPlus) : HS 2) ∈
        exitArc ζ baseU := by
  set w := frameC • rp1ToBdPlus.symm v
  have hexit : ∀ k, ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v k :
      HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ baseU ↔
        ((Pospos.R ζ 1 (-l))⁻¹ ^ (k + 1)) • w ∈ Pospos.E ζ 1 := fun k => by
    rw [mem_exitArc_parab_iff, frameC_labelSeq, ← mul_smul, ← pow_succ']
  have hl' : Real.tanh (ζ / 4) < -l * 1 := by linarith
  have hd := Pospos.destruction_sharp hζ one_pos hl'
  have hk : ∃ k, ((Pospos.R ζ 1 (-l))⁻¹ ^ (k + 1)) • w ∈ Pospos.E ζ 1 := by
    by_cases h0 : w ∈ Pospos.E ζ 1
    · by_cases h1 : (Pospos.R ζ 1 (-l))⁻¹ • w ∈ Pospos.E ζ 1
      · exact ⟨0, by rwa [zero_add, pow_one]⟩
      · obtain ⟨m, -, hm⟩ := (hd _ h1).2
        exact ⟨m, by rwa [pow_succ, mul_smul]⟩
    · obtain ⟨m, hm1, hm⟩ := (hd w h0).2
      exact ⟨m - 1, by rwa [Nat.sub_add_cancel hm1]⟩
  have hk' : ∃ k, ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v k :
      HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ baseU := by
    obtain ⟨k, h⟩ := hk
    exact ⟨k, (hexit k).2 h⟩
  classical
  exact ⟨Nat.find hk', fun k hk => Nat.find_min hk' hk, Nat.find_spec hk'⟩

/-! ## 3. The photon end -/

/-- The direction `(cos π(α − t), cos π(α + t), sin π(α + t))`: up to the factor
`2 sin π(α − t)`, the vector `labelPairVec` of `(bdPt t, bdPt α)`. -/
def pairVec (α t : ℝ) : 𝕄 :=
  mink3 (Real.cos (Real.pi * (α - t))) (Real.cos (Real.pi * (α + t)))
    (Real.sin (Real.pi * (α + t)))

theorem pairVec_ne_zero (α t : ℝ) : pairVec α t ≠ 0 := by
  intro h
  have h1 : (pairVec α t).2 0 = 0 := by rw [h]; rfl
  have h2 : (pairVec α t).2 1 = 0 := by rw [h]; rfl
  simp only [pairVec, mink3_snd_zero, mink3_snd_one] at h1 h2
  have := Real.sin_sq_add_cos_sq (Real.pi * (α + t))
  rw [h1, h2] at this
  norm_num at this

theorem labelPairVec_bdPt (α t : ℝ) :
    labelPairVec (((bdPt t : HS.piece 2 .bdPlus) : HS 2) : 𝕄)
        (((bdPt α : HS.piece 2 .bdPlus) : HS 2) : 𝕄) =
      (2 * Real.sin (Real.pi * (α - t))) • pairVec α t := by
  rw [coe_bdPt, coe_bdPt]
  set x := Real.pi * (α + t)
  set y := Real.pi * (α - t)
  have ea : 2 * Real.pi * α = x + y := by simp only [x, y]; ring
  have et : 2 * Real.pi * t = x - y := by simp only [x, y]; ring
  have hx := Real.sin_sq_add_cos_sq x
  apply mink3_ext
  · simp only [labelPairVec, pairVec, mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.smul_fst,
      smul_eq_mul, ea, et, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
    linear_combination (2 * Real.sin y * Real.cos y) * hx
  · simp only [labelPairVec, pairVec, mink3_snd_zero, mink3_snd_one, Prod.smul_snd,
      PiLp.smul_apply, smul_eq_mul, ea, et, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
    ring
  · simp only [labelPairVec, pairVec, mink3_snd_zero, mink3_snd_one, Prod.smul_snd,
      PiLp.smul_apply, smul_eq_mul, ea, et, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
    ring

/-- **The new lemma**: the point of `dS²` with labels `bdPt t`, `bdPt α` is the normalisation of
`pairVec α t` for `t ∈ ]α − 1, α[`. -/
theorem coe_pairPt_eq {α t : ℝ} (ht : t ∈ Ioo (α - 1) α) :
    (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem ht) : HS 2) =
      rayNormalize (HS.pole 2) (pairVec α t) := by
  show rayNormalize (HS.pole 2) ((1 : ℝ) • labelPairVec (((bdPt t : HS.piece 2 .bdPlus) : HS 2) : 𝕄)
    (((bdPt α : HS.piece 2 .bdPlus) : HS 2) : 𝕄)) = _
  rw [one_smul, labelPairVec_bdPt]
  refine rayNormalize_smul_of_pos _ (pairVec_ne_zero α t) ?_
  have : 0 < Real.sin (Real.pi * (α - t)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith [ht.2]))
      (by nlinarith [ht.1, Real.pi_pos])
  linarith

/-- **… and it tends to the photon `bdPt α`** as `t → α`: the inverse of the label pair extends
continuously to the diagonal from below. -/
theorem tendsto_pairVec (α : ℝ) :
    Tendsto (fun t => rayNormalize (HS.pole 2) (pairVec α t)) (𝓝 α)
      (𝓝 ((bdPt α : HS.piece 2 .bdPlus) : HS 2)) := by
  have hc : Continuous (pairVec α) := by
    unfold pairVec
    exact continuous_mink3 (Real.continuous_cos.comp (continuous_const.mul
      (continuous_const.sub continuous_id))) (Real.continuous_cos.comp (continuous_const.mul
      (continuous_const.add continuous_id))) (Real.continuous_sin.comp (continuous_const.mul
      (continuous_const.add continuous_id)))
  have e : rayNormalize (HS.pole 2) (pairVec α α) = ((bdPt α : HS.piece 2 .bdPlus) : HS 2) := by
    have : pairVec α α = (((bdPt α : HS.piece 2 .bdPlus) : HS 2) : 𝕄) := by
      rw [coe_bdPt, pairVec, sub_self, mul_zero, Real.cos_zero]
      congr 2 <;> ring
    rw [this, rayNormalize_raySphere]
  rw [← e]
  exact (continuousAt_rayNormalize _ (pairVec_ne_zero α α)).tendsto.comp (hc.tendsto α)

/-- The pairs `pairPt (bdPt t) (bdPt α)` tend to `bdPt α` as `t` increases to `α`. -/
theorem tendsto_pairPt (α : ℝ) :
    ∀ U ∈ 𝓝 ((bdPt α : HS.piece 2 .bdPlus) : HS 2), ∀ᶠ t in 𝓝[<] α,
      ∀ ht : t ∈ Ioo (α - 1) α, (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem ht) : HS 2) ∈ U := by
  intro U hU
  filter_upwards [nhdsWithin_le_nhds (tendsto_pairVec α hU)] with t ht ht'
  rw [coe_pairPt_eq ht']
  exact ht

/-- `bandMap` sees only the point of `HS²`. -/
theorem bandMap_congr (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {σ σ' : HS 2} (h : InBand ζ u₀ σ) (h' : InBand ζ u₀ σ') (e : σ = σ') :
    bandMap hζ hu₀ hP (bandPt h) = bandMap hζ hu₀ hP (bandPt h') := by
  subst e; rfl

/-- **The leaf from the cut leaf into the band, without the exit condition**: the first arc of
`GX.PosposLeaf.leafReturn` (from `ℓpt v` into `V₊`) and the twist, with the twisted label `ta`
kept below the label `β` of `P v` (the side lemma applied a second time, with `ζ′ < F(β) − F₀`). -/
theorem leaf_to_band (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) {β : ℝ} (hβw : β ∈ Win) (hβv : P • v = bdPt β)
    (hβF : hsTorusF (u₀ : HS 2) < angF β) :
    ∃ ta ∈ Win, ta < β ∧ hsTorusF (u₀ : HS 2) < angF ta ∧
      ∃ (hβa : ta ∈ Ioo (β - 1) β)
        (h : InBand ζ u₀ (pairPt (bdPt ta) (bdPt β) (bdPt_ne_of_mem hβa) : HS 2)),
        (surgered hζ hu₀ hP).IsoFutLeafRel 1
          (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv))
          (bandMap hζ hu₀ hP (bandPt h)) := by
  set F₀ := hsTorusF (u₀ : HS 2) with hF₀def
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hu₀
  have hF₀ : angF t₀ = F₀ := by rw [← (window_bdPt ht₀).2, ht₀u]
  have hmono := strictMonoOn_angF
  have ht0β : t₀ < β := (hmono.lt_iff_lt ht₀ hβw).1 (by rw [hF₀]; exact hβF)
  obtain ⟨α, hα, hαv⟩ := exists_bdPt_eq (a := t₀) (w := v) (by rw [ht₀u]; exact hv)
  set ζ' := min ζ (angF β - F₀) with hζ'def
  have hζ' : 0 < ζ' := lt_min hζ (by linarith)
  obtain ⟨δ, hδ, hside⟩ := side hζ hu₀ hP
  obtain ⟨δ', hδ', hside'⟩ := side hζ' hu₀ hP
  set tm := min α β with htmdef
  have htm : t₀ < tm := lt_min hα.1 ht0β
  have htmw : tm ∈ Win := ⟨by linarith [ht₀.1], lt_of_le_of_lt (min_le_right _ _) hβw.2⟩
  have hsubW : ∀ {a b : ℝ}, a ∈ Win → b ∈ Win → Icc a b ⊆ Win := fun ha hb x hx =>
    ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
  set m := min (min δ δ') (min ζ (angF tm - F₀)) with hmdef
  have hm : 0 < m := lt_min (lt_min hδ hδ') (lt_min hζ (by have := hmono ht₀ htmw htm; linarith))
  have hm1 : m ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm1' : m ≤ δ' := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm2 : m ≤ ζ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m ≤ angF tm - F₀ := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨t₁, ht₁, ht₁F⟩ := intermediate_value_Ioo htm.le (continuousOn_angF.mono (hsubW ht₀ htmw))
    (show F₀ + m / 2 ∈ Ioo (angF t₀) (angF tm) from ⟨by linarith, by linarith⟩)
  have ht₁w : t₁ ∈ Win := hsubW ht₀ htmw ⟨ht₁.1.le, ht₁.2.le⟩
  have ht₁α : t₁ < α := lt_of_lt_of_le ht₁.2 (min_le_left _ _)
  have hα0 : t₀ ∈ Ioo (α - 1) α := ⟨by linarith [hα.2], hα.1⟩
  have hα1 : t₁ ∈ Ioo (α - 1) α := ⟨by linarith [hα.2, ht₁.1], ht₁α⟩
  have hVP : ∀ (t : ℝ) (h : t ∈ Ioo (α - 1) α), t₀ < t → t ≤ t₁ →
      (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) ∈ VPlus ζ u₀ P ∧
        hsTorusF (P • (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2)) < F₀ + ζ' := by
    intro t h h0 h1
    have htw : t ∈ Win := hsubW ht₀ ht₁w ⟨h0.le, h1⟩
    obtain ⟨hX, hF⟩ := window_pairPt htw _ (bdPt_ne_of_mem h)
    have hd := (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h)).2
    have hlo : F₀ < hsTorusF (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) := by
      rw [hF, ← hF₀]; exact hmono ht₀ htw h0
    have hhi : hsTorusF (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) ≤ F₀ + m / 2 := by
      rw [hF, ← ht₁F]; exact hmono.monotoneOn htw ht₁w h1
    obtain ⟨r1, r2, r3⟩ := hside _ hd hX hlo (by linarith)
    obtain ⟨-, -, r3'⟩ := hside' _ hd hX hlo (by linarith)
    exact ⟨⟨⟨hd, hX, hlo, by linarith⟩, ⟨(HS.smul_mem_piece_iff P).2 hd, r1, r2, r3⟩⟩, r3'⟩
  obtain ⟨s₁, hs₁0, hs₁, hr₁⟩ := exists_leaf_param hα0 hα1 ht₁.1.le
  have hV1 : ∀ r ∈ Icc 0 s₁,
      isoCurve 1 (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2) r ∈ V hζ hu₀ hP := by
    intro r hr
    obtain ⟨t, ht, htm', he⟩ := hr₁ r hr
    rw [he]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      exact Or.inl (Or.inr ⟨mem_closedDS_of_mem_deSitter (pairPt _ _ _).2, (pairPt _ _ _).2,
        (dsLabel_pairPt _ _ _).trans ht₀u⟩)
    · exact Or.inr (hVP t htm' h ht.2).1
  have A1 := isoFutLeafRel_ι₂ hζ hu₀ hP (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0)).2 hs₁0 hV1
  set σ₁ := pairPt (bdPt t₁) (bdPt α) (bdPt_ne_of_mem hα1) with hσ₁def
  have hσ₁P : (σ₁ : HS 2) ∈ VPlus ζ u₀ P := (hVP t₁ hα1 ht₁.1 le_rfl).1
  have hσ₁ζ' : hsTorusF (P • (σ₁ : HS 2)) < F₀ + ζ' := (hVP t₁ hα1 ht₁.1 le_rfl).2
  have hPσ₁ := smul_pairPt P (bdPt t₁) (bdPt α) (bdPt_ne_of_mem hα1)
  have hX1 : 0 < hsTorusX ((P • bdPt t₁ : HS.piece 2 .bdPlus) : HS 2) := by
    have e : hsTorusX ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) =
        hsTorusX ((P • bdPt t₁ : HS.piece 2 .bdPlus) : HS 2) := by
      rw [hPσ₁, hsTorusX_pairPt]
    rw [← e]; exact hσ₁P.2.2.1
  obtain ⟨ta, htaw, htau⟩ := PosposLeaf.exists_window hX1
  have hne1 : P • bdPt t₁ ≠ P • bdPt α := fun e => bdPt_ne_of_mem hα1 (smul_left_cancel P e)
  have hFa : hsTorusF (pairPt (P • bdPt t₁) (P • bdPt α) hne1 : HS 2) = angF ta := by
    have hne2 : bdPt ta ≠ P • bdPt α := by rw [htau]; exact hne1
    have := (window_pairPt htaw (P • bdPt α) hne2).2
    rwa [pairPt_congr hne2 htau (rfl : P • bdPt α = P • bdPt α)] at this
  have hFa1 : F₀ < angF ta ∧ angF ta < F₀ + ζ ∧ angF ta < F₀ + ζ' := by
    have h2 : F₀ < hsTorusF ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) ∧
        hsTorusF ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) < F₀ + ζ := hσ₁P.2.2.2
    have h3 : hsTorusF ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) < F₀ + ζ' := hσ₁ζ'
    rw [hPσ₁, hFa] at h2 h3
    exact ⟨h2.1, h2.2, h3⟩
  have htaβ : ta < β := (hmono.lt_iff_lt htaw hβw).1 (by
    have : ζ' ≤ angF β - F₀ := min_le_right _ _
    linarith [hFa1.2.2])
  have hβa : ta ∈ Ioo (β - 1) β := ⟨by linarith [hβw.2, htaw.1], htaβ⟩
  set τa := pairPt (bdPt ta) (bdPt β) (bdPt_ne_of_mem hβa) with hτadef
  have hPσ₁τ : P • σ₁ = τa := by
    rw [hPσ₁]
    exact pairPt_congr _ htau.symm (by rw [hαv, hβv])
  have hτaB : InBand ζ u₀ (τa : HS 2) := by
    obtain ⟨hX, hF⟩ := window_pairPt htaw _ (bdPt_ne_of_mem hβa)
    refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS
      (mem_closedDS_of_mem_deSitter (pairPt _ _ _).2)).2 hX.ne', ?_, ?_⟩ <;> rw [hF]
    · exact hFa1.1
    · linarith [hFa1.2.1]
  refine ⟨ta, htaw, htaβ, hFa1.1, hβa, hτaB, ?_⟩
  have E2 : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
      ⟨isoCurve 1 (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2) s₁,
        hV1 s₁ ⟨hs₁0, le_rfl⟩⟩ = bandMap hζ hu₀ hP (bandPt hτaB) := by
    have e1 : (⟨isoCurve 1 (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2) s₁,
        hV1 s₁ ⟨hs₁0, le_rfl⟩⟩ : V hζ hu₀ hP) = j₂ hζ hu₀ hP ⟨σ₁, Or.inr hσ₁P⟩ := Subtype.ext hs₁
    rw [e1, ι₂_eq_ι₁_of_VPlus hζ hu₀ hP hσ₁P]
    refine congrArg (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext ?_)
    refine congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext ?_)
    show P • (σ₁ : HS 2) = (τa : HS 2)
    exact congrArg Subtype.val hPσ₁τ
  have E0 : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv) =
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        ⟨(pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2),
          by simpa [isoCurve_zero] using hV1 0 ⟨le_rfl, hs₁0⟩⟩ :=
    congrArg (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext
      (show (pairPt u₀ v hv.symm : HS 2) = (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2)
        from congrArg Subtype.val (pairPt_congr _ ht₀u.symm hαv.symm)))
  rw [E0]
  rw [E2] at A1
  exact A1

/-- **Along the leaf over `bdPt β` in the band**: from the point with moving label `bdPt ta` to
the one with `bdPt t` (`ta ≤ t`), when the segment stays over the band. -/
theorem rel_band_leaf (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {β ta t : ℝ} (hβa : ta ∈ Ioo (β - 1) β) (ht : t ∈ Ioo (β - 1) β) (hle : ta ≤ t)
    (hband : ∀ t' ∈ Icc ta t, ∀ h : t' ∈ Ioo (β - 1) β,
      InBand ζ u₀ (pairPt (bdPt t') (bdPt β) (bdPt_ne_of_mem h) : HS 2))
    (h₁ : InBand ζ u₀ (pairPt (bdPt ta) (bdPt β) (bdPt_ne_of_mem hβa) : HS 2))
    (h₂ : InBand ζ u₀ (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2)) :
    (surgered hζ hu₀ hP).IsoFutLeafRel 1 (bandMap hζ hu₀ hP (bandPt h₁))
      (bandMap hζ hu₀ hP (bandPt h₂)) := by
  obtain ⟨s', hs'0, hs', hr⟩ := exists_leaf_param hβa ht hle
  have hU : ∀ r ∈ Icc 0 s', InBand ζ u₀
      (isoCurve 1 (pairPt (bdPt ta) (bdPt β) (bdPt_ne_of_mem hβa) : HS 2) r) := by
    intro r hr'
    obtain ⟨t'', ht'', h, he⟩ := hr r hr'
    rw [he]
    exact hband t'' ht'' h
  have A := isoFutLeafRel_band hζ hu₀ hP (pairPt (bdPt ta) (bdPt β) (bdPt_ne_of_mem hβa)).2 hs'0 hU
  rw [bandMap_congr hζ hu₀ hP (hU s' ⟨hs'0, le_rfl⟩) h₂ hs'] at A
  exact A

open Classical in
/-- `bandMap` extended to `HS²` (by `d` off the band). -/
def bandExt (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    (d : Space hζ hu₀ hP) (σ : HS 2) : Space hζ hu₀ hP :=
  if h : InBand ζ u₀ σ then bandMap hζ hu₀ hP (bandPt h) else d

theorem bandExt_of_mem (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    (d : Space hζ hu₀ hP) {σ : HS 2} (h : InBand ζ u₀ σ) :
    bandExt hζ hu₀ hP d σ = bandMap hζ hu₀ hP (bandPt h) := by
  rw [bandExt, dif_pos h]

theorem isOpen_inBand (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : IsOpen {σ : HS 2 | InBand ζ u₀ σ} := by
  have h := continuousOn_hsTorusF.isOpen_inter_preimage hsTorusOmega.isOpen
    (isOpen_Ioo (a := hsTorusF (u₀ : HS 2)) (b := hsTorusF (u₀ : HS 2) + 2 * ζ))
  convert h using 1
  ext σ
  simp only [InBand, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ioo, SetLike.mem_coe]

theorem continuous_bandMap (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) : Continuous (bandMap hζ hu₀ hP) :=
  continuous_iff_continuousAt.2 fun z => by
    obtain ⟨ψ, hz, hψ, -⟩ := exists_isIso_bandMap hζ hu₀ hP z
    rw [← hψ]
    exact ψ.continuousAt hz

theorem continuousAt_bandExt (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) (d : Space hζ hu₀ hP) {σ : HS 2} (h : InBand ζ u₀ σ) :
    ContinuousAt (bandExt hζ hu₀ hP d) σ := by
  have hO := isOpen_inBand ζ u₀
  refine (ContinuousOn.continuousAt ?_ (hO.mem_nhds h))
  rw [continuousOn_iff_continuous_restrict]
  have e : {σ : HS 2 | InBand ζ u₀ σ}.restrict (bandExt hζ hu₀ hP d) =
      fun x => bandMap hζ hu₀ hP (bandPt x.2) := by
    funext x
    exact bandExt_of_mem hζ hu₀ hP d x.2
  rw [e]
  have hc : Continuous fun x : {σ : HS 2 | InBand ζ u₀ σ} => (bandPt x.2 : band ζ u₀) := by
    have h1 : Continuous fun x : {σ : HS 2 | InBand ζ u₀ σ} =>
        (HSTorus.mk ζ (x : HS 2) x.2.1 : HSTorus ζ) := continuous_subtype_val.subtype_mk _
    exact h1.subtype_mk _
  exact (continuous_bandMap hζ hu₀ hP).comp hc

/-- **(3) The photon end** (any `u₀` over `I`, any `P` fixing it): for `v ≠ u₀` whose twisted
label `P v` lies on the exit arc and is not its end `B_ζ u₀`, the photon `q = ι₁ (π (P v))` is a
regular point of the surgered surface read in `∂ℍ²₊`, and the future `1`-leaf from `ℓpt v` runs,
off the cut leaf (in `range ι₁`), along a ray `c` converging to `q`. -/
theorem photon_end (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hin : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀)
    (hend : P • v ≠ HS.boost (1 : Fin 2) ζ • u₀) :
    ∃ h : InBand ζ u₀ ((P • v : HS.piece 2 .bdPlus) : HS 2),
      bandMap hζ hu₀ hP (bandPt h) ∈ (surgered hζ hu₀ hP).regPiece .bdPlus ∧
      ∃ (c : ℝ → Space hζ hu₀ hP) (a b : ℝ), a < b ∧
        (∀ t ∈ Ico a b, (surgered hζ hu₀ hP).IsoFutLeafRel 1
          (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv)) (c t) ∧
          c t ∈ range (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP))) ∧
        (∀ t ∈ Ico a b, ∀ t' ∈ Ico a b, t ≤ t' → (surgered hζ hu₀ hP).IsoFutLeafRel 1 (c t) (c t')) ∧
        Tendsto c (𝓝[<] b) (𝓝 (bandMap hζ hu₀ hP (bandPt h))) := by
  set F₀ := hsTorusF (u₀ : HS 2) with hF₀def
  have hX : 0 < hsTorusX ((P • v : HS.piece 2 .bdPlus) : HS 2) := hin.2.1
  obtain ⟨β, hβw, hβv⟩ := PosposLeaf.exists_window hX
  have hFβ : hsTorusF ((P • v : HS.piece 2 .bdPlus) : HS 2) = angF β := by
    rw [← hβv]; exact (window_bdPt hβw).2
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hu₀
  have hF₀ : angF t₀ = F₀ := by rw [← (window_bdPt ht₀).2, ht₀u]
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have hF₂ : angF t₂ = F₀ + 2 * ζ := by rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  have hmono := strictMonoOn_angF
  have hlo : F₀ < angF β := by
    have h0 := hin.2.2.1
    rw [hFβ] at h0
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have e := hmono.injOn ht₀ hβw (show angF t₀ = angF β by rw [hF₀]; exact h)
      apply hv
      have hPu : P • u₀ = u₀ := Subtype.ext hP
      refine smul_left_cancel P ?_
      rw [hPu, ← hβv, ← e, ht₀u]
  have hhi : angF β < F₀ + 2 * ζ := by
    have h0 := hin.2.2.2
    rw [hFβ] at h0
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have e := hmono.injOn hβw ht₂ (show angF β = angF t₂ by rw [hF₂]; exact h)
      apply hend
      rw [← hβv, e, ht₂u]
  have h : InBand ζ u₀ ((P • v : HS.piece 2 .bdPlus) : HS 2) :=
    ⟨(mem_hsTorusOmega_iff_of_mem_closedDS (bdPlus_mem_closedDS _)).2 hX.ne',
      by rw [hFβ]; exact hlo, by rw [hFβ]; exact hhi⟩
  refine ⟨h, ?_⟩
  obtain ⟨ta, htaw, htaβ, htaF, hβa, hτa, hrel⟩ := leaf_to_band hζ hu₀ hP hv hβw hβv.symm hlo
  have hsubW : ∀ {a b : ℝ}, a ∈ Win → b ∈ Win → Icc a b ⊆ Win := fun ha hb x hx =>
    ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
  have hInB : ∀ (t : ℝ) (ht : t ∈ Ioo (β - 1) β), ta ≤ t →
      InBand ζ u₀ (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2) := by
    intro t ht hle
    have htw : t ∈ Win := hsubW htaw hβw ⟨hle, ht.2.le⟩
    obtain ⟨hXt, hFt⟩ := window_pairPt htw _ (bdPt_ne_of_mem ht)
    refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS
      (mem_closedDS_of_mem_deSitter (pairPt _ _ _).2)).2 hXt.ne', ?_, ?_⟩ <;> rw [hFt]
    · linarith [hmono.monotoneOn htaw htw hle]
    · linarith [hmono htw hβw ht.2]
  have hIoo : ∀ t ∈ Ico ta β, t ∈ Ioo (β - 1) β := fun t ht => ⟨by linarith [hβa.1, ht.1], ht.2⟩
  set q := bandMap hζ hu₀ hP (bandPt h) with hqdef
  set c : ℝ → Space hζ hu₀ hP := fun t => bandExt hζ hu₀ hP q (rayNormalize (HS.pole 2) (pairVec β t))
    with hcdef
  have hc : ∀ t (ht : t ∈ Ico ta β), c t = bandMap hζ hu₀ hP (bandPt (hInB t (hIoo t ht) ht.1)) := by
    intro t ht
    simp only [hcdef]
    rw [← coe_pairPt_eq (hIoo t ht)]
    exact bandExt_of_mem hζ hu₀ hP q _
  refine ⟨?_, c, ta, β, htaβ, fun t ht => ⟨?_, ?_⟩, fun t ht t' ht' hle => ?_, ?_⟩
  · obtain ⟨ψ, hz, hψ, hiso⟩ := exists_isIso_bandMap hζ hu₀ hP (bandPt h)
    rw [hqdef, ← hψ]
    refine mem_regPiece_of_isIso hiso hz ⟨(hsTorusChart ζ (bandPt h : HSTorus ζ)).subtypeRestr
      (s := band ζ u₀) ⟨bandPt h⟩, ⟨_, hsTorusChart_mem ζ _, _, rfl⟩, ?_, (P • v).2⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source, hsTorusChart_source]; trivial
  · rw [hc t ht]
    exact SingularHSStructure.isoFutLeafRel_trans hrel (rel_band_leaf hζ hu₀ hP hβa (hIoo t ht)
      ht.1 (fun t' ht' h' => hInB t' h' ht'.1) hτa _)
  · rw [hc t ht]; exact ⟨_, rfl⟩
  · rw [hc t ht, hc t' ht']
    exact rel_band_leaf hζ hu₀ hP (hIoo t ht) (hIoo t' ht') hle
      (fun t'' ht'' h' => hInB t'' h' (le_trans ht.1 ht''.1)) _ _
  · have h2 := tendsto_pairVec β
    rw [hβv] at h2
    have h3 := (continuousAt_bandExt hζ hu₀ hP q h).tendsto.comp h2
    rw [bandExt_of_mem hζ hu₀ hP q h] at h3
    exact h3.mono_left nhdsWithin_le_nhds

/-- The photon end is `ι₁` of the class of `P v`, as the roadmap writes it. -/
theorem bandMap_bandPt_eq (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {σ : HS 2} (h : InBand ζ u₀ σ) :
    bandMap hζ hu₀ hP (bandPt h) = Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
      ⟨orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ h.1), orbitMk_notMem_K_of_band hζ h.2⟩ := rfl

/-- **The photon end is an accumulation point of the future leaf**: every neighbourhood of `q`
contains a point `p` with `ℓpt v →⁺ p`. -/
theorem photon_end_mem_closure (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hin : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀)
    (hend : P • v ≠ HS.boost (1 : Fin 2) ζ • u₀) :
    ∃ h : InBand ζ u₀ ((P • v : HS.piece 2 .bdPlus) : HS 2),
      bandMap hζ hu₀ hP (bandPt h) ∈ (surgered hζ hu₀ hP).regPiece .bdPlus ∧
      ∀ U ∈ 𝓝 (bandMap hζ hu₀ hP (bandPt h)), ∃ p ∈ U, (surgered hζ hu₀ hP).IsoFutLeafRel 1
        (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv)) p := by
  obtain ⟨h, hreg, c, a, b, hab, hc, -, hT⟩ := photon_end hζ hu₀ hP hv hin hend
  refine ⟨h, hreg, fun U hU => ?_⟩
  have h1 : ∀ᶠ t in 𝓝[<] b, c t ∈ U := hT hU
  have h2 : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b := Ioo_mem_nhdsLT hab
  obtain ⟨t, htU, ht⟩ := (h1.and h2).exists
  exact ⟨c t, htU, (hc t (Ioo_subset_Ico_self ht)).1⟩

/-- The twisted label of a point of the cut leaf is never the end `u₀` of the exit arc. -/
theorem twisted_ne_u₀ (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) :
    P • v ≠ u₀ := fun h => hv (smul_left_cancel P (h.trans (Subtype.ext hP).symm))

/-! ## 4. Assembly -/

/-- **(4) The future ends of the leaves through the cut leaf** (`λ < −tanh(ζ/4)`, DEC-296's
surgered surface): from `ℓpt v`, `v ≠ u₀`, the future `1`-leaf returns to the cut leaf `n` times,
through `ℓpt v₁, …, ℓpt v_n`, and then either its twisted label `P_λ v_n` is the end `B_ζ u₀` of
the exit arc, or it runs off the cut leaf to the photon `q = ι₁ (π (P_λ v_n))`, a point of
`regPiece .bdPlus`. -/
theorem leafEnds_future (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4))
    {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU) :
    ∃ n : ℕ, (∀ k < n, ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v k :
        HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU) ∧
      ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v n : HS.piece 2 .bdPlus) : HS 2) ∈
        exitArc ζ baseU ∧
      ∃ hn : labelSeq ζ (PosposGlue.parab l) v n ≠ baseU,
        (Surf hζ l).IsoFutLeafRel 1 (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv))
          (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) _ hn)) ∧
        (PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v n =
            HS.boost (1 : Fin 2) ζ • baseU ∨
          ∃ h : InBand ζ baseU
              ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v n :
                HS.piece 2 .bdPlus) : HS 2),
            bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h) ∈
              (Surf hζ l).regPiece .bdPlus ∧
            ∃ (c : ℝ → Sp hζ l) (a b : ℝ), a < b ∧
              (∀ t ∈ Ico a b, (Surf hζ l).IsoFutLeafRel 1
                (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)) (c t) ∧
                c t ∈ range (i₁ hζ l)) ∧
              Tendsto c (𝓝[<] b)
                (𝓝 (bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h)))) := by
  obtain ⟨n, hlt, hn⟩ := exists_first_exit hζ hl v
  obtain ⟨hn', hrel⟩ := iterate_leafReturn hζ hsTorusX_baseU (parab_smul_baseU l) hv n hlt
  refine ⟨n, hlt, hn, hn', hrel, ?_⟩
  by_cases hend : PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v n =
      HS.boost (1 : Fin 2) ζ • baseU
  · exact Or.inl hend
  · obtain ⟨h, hreg, c, a, b, hab, hc, -, hT⟩ :=
      photon_end hζ hsTorusX_baseU (parab_smul_baseU l) hn' hn hend
    exact Or.inr ⟨h, hreg, c, a, b, hab, fun t ht =>
      ⟨SingularHSStructure.isoFutLeafRel_trans hrel (hc t ht).1, (hc t ht).2⟩, hT⟩

/-! ## 5. The contrast -/

/-- **(5) The other regime** (`λ ≥ −tanh(ζ/4)`): a fixed label `v ≠ u₀` of the return map, with a
closed causal curve through `ℓpt v` (as `GX.PosposSurvival.exists_ccc_cutLeaf`), whose iterates
never reach the exit arc. -/
theorem survival_never_exits (hζ : 0 < ζ) {l : ℝ} (hl : -Real.tanh (ζ / 4) ≤ l) :
    ∃ v : HS.piece 2 .bdPlus, ∃ hv : v ≠ baseU,
      (∀ k, labelSeq ζ (PosposGlue.parab l) v k = v ∧
        ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v k : HS.piece 2 .bdPlus) : HS 2) ∉
          exitArc ζ baseU) ∧
      ∃ γ : ℝ → Sp hζ l, (Surf hζ l).IsClosedCausalCurve γ ∧
        γ 0 = i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv) := by
  obtain ⟨w, hw, hfix, -⟩ :=
    Pospos.survival_orbit hζ one_pos (l := -l) (by rw [mul_one]; linarith)
  obtain ⟨hv, hfix', γ, hγ, h0⟩ := exists_ccc_of_fixed hζ l hw hfix
  have hexit := (mem_exitArc_baseU_iff' ζ _).not.2 (exit_of_fixed ζ l hfix hw)
  have hseq : ∀ k, labelSeq ζ (PosposGlue.parab l) (rp1ToBdPlus (frameC⁻¹ • w)) k =
      rp1ToBdPlus (frameC⁻¹ • w) := by
    intro k
    induction k with
    | zero => exact labelSeq_zero _
    | succ k ih => rw [labelSeq_succ, ih, hfix']
  exact ⟨_, hv, fun k => ⟨hseq k, by rw [hseq k]; exact hexit⟩, γ, hγ, h0⟩

/-! ## 6. Instances -/

/-- The photon `[1 : 1]` (`X = 0`, `Y = 1`). -/
def vLeafEnd : HS.piece 2 .bdPlus := rp1ToBdPlus (RP1.mk ⟨1, 1⟩)

theorem vLeafEnd_vec_ne : (⟨1, 1⟩ : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; norm_num at this

theorem vLeafEnd_ne : vLeafEnd ≠ baseU := fun h => by
  have := congrArg (fun w : HS.piece 2 .bdPlus => hsTorusY (w : HS 2)) h
  simp only [vLeafEnd, baseU, hsTorusY_rp1ToBdPlus, mk_im vLeafEnd_vec_ne] at this
  norm_num at this

theorem three_one_ne : (⟨3, 1⟩ : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; norm_num at this

/-- `P_{−1} [1 : 1] = [3 : 1]`. -/
theorem parab_neg_one_smul_vLeafEnd :
    PosposGlue.parab (-1) • vLeafEnd = rp1ToBdPlus (RP1.mk ⟨3, 1⟩) := by
  rw [vLeafEnd, PosposGlue.parab, spinLorentz_smul_bdPlus, slUpper_smul_mk _ vLeafEnd_vec_ne]
  congr 2
  apply Complex.ext <;> norm_num

/-- In the frame, `[3 : 1]` is `pt (1/2)`. -/
theorem frameC_smul_three_one : frameC • RP1.mk ⟨3, 1⟩ = Pospos.pt (1 / 2) := by
  rw [frameC_smul_mk three_one_ne, Pospos.pt,
    Pospos.mk_eq_mk_iff_cross _ (Pospos.pt_vec_ne_zero _)]
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add]
    ring
  · intro h
    have := congrArg Complex.im h
    simp only [Complex.zero_im] at this
    norm_num at this

/-- In the frame, `B₁ u₀` is `pt e^{−1}`. -/
theorem frameC_smul_boost_baseU (ζ : ℝ) :
    frameC • rp1ToBdPlus.symm (HS.boost (1 : Fin 2) ζ • baseU) = Pospos.pt (Real.exp (-ζ)) := by
  have h1 : (1 : RP1) = RP1.mk 1 := by
    have := RP1.mk_circle 1
    rw [Circle.coe_one, one_pow] at this
    exact this.symm
  rw [baseU, ← spinLorentz_boostSL1, spinLorentz_smul_bdPlus, Homeomorph.symm_apply_apply,
    ← mul_smul, frameC_mul_boostSL1, mul_smul, h1, frameC_smul_mk one_ne_zero]
  have e : RP1.mk ⟨(√2)⁻¹ * ((1 : ℂ).re - (1 : ℂ).im), (√2)⁻¹ * ((1 : ℂ).re + (1 : ℂ).im)⟩ =
      Pospos.pt 1 := by
    rw [Pospos.pt, Pospos.mk_eq_mk_iff_cross _ (Pospos.pt_vec_ne_zero _)]
    · simp
    · intro h
      have := congrArg Complex.im h
      simp only [Complex.zero_im, Complex.one_re, Complex.one_im, add_zero, mul_one] at this
      have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
      linarith
  rw [e, S_smul_pt, mul_one]

/-- The twisted label `[3 : 1]` lies on the exit arc and is not its end `B₁ u₀`. -/
theorem vLeafEnd_exit :
    ((PosposGlue.parab (-1) • vLeafEnd : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc 1 baseU ∧
      PosposGlue.parab (-1) • vLeafEnd ≠ HS.boost (1 : Fin 2) 1 • baseU := by
  rw [parab_neg_one_smul_vLeafEnd]
  refine ⟨(mem_exitArc_baseU_iff 1 _).2 ⟨1 / 2, ⟨Real.exp_neg_one_lt_half.le, by norm_num⟩,
    frameC_smul_three_one.symm⟩, fun h => ?_⟩
  have h2 := congrArg (fun w => frameC • rp1ToBdPlus.symm w) h
  simp only [Homeomorph.symm_apply_apply] at h2
  rw [frameC_smul_three_one, frameC_smul_boost_baseU] at h2
  have h3 := Pospos.pt_injective h2
  linarith [Real.exp_neg_one_lt_half]

/-- **Instance** (`ζ = 1`, `λ = −1`, the regime `λ < −tanh(1/4)` of `causal_one_instance`;
`v = [1 : 1]`, `P_{−1} v = [3 : 1]`): the future `1`-leaf from `ℓpt v` has its photon end
`q = ι₁ (π [3 : 1])`, a point of `regPiece .bdPlus` of the surgered surface, approached by a
future leaf ray off the cut leaf; the first exit is at `n = 0`. -/
theorem leafEnd_one_instance :
    (-1 : ℝ) < -Real.tanh (1 / 4) ∧
    ((PosposGlue.parab (-1) • labelSeq 1 (PosposGlue.parab (-1)) vLeafEnd 0 :
      HS.piece 2 .bdPlus) : HS 2) ∈ exitArc 1 baseU ∧
    ∃ h : InBand 1 baseU ((PosposGlue.parab (-1) • vLeafEnd : HS.piece 2 .bdPlus) : HS 2),
      bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h) ∈
        (Surf one_pos (-1)).regPiece .bdPlus ∧
      ∃ (c : ℝ → Sp one_pos (-1)) (a b : ℝ), a < b ∧
        (∀ t ∈ Ico a b, (Surf one_pos (-1)).IsoFutLeafRel 1
          (i₂ one_pos (-1) (ℓV one_pos hsTorusX_baseU (parab_smul_baseU (-1)) vLeafEnd vLeafEnd_ne))
          (c t) ∧ c t ∈ range (i₁ one_pos (-1))) ∧
        Tendsto c (𝓝[<] b) (𝓝 (bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h))) := by
  have ht := Pospos.tanh_quarter_one_lt_one
  refine ⟨by linarith, by rw [labelSeq_zero]; exact vLeafEnd_exit.1, ?_⟩
  obtain ⟨h, hreg, c, a, b, hab, hc, -, hT⟩ := photon_end one_pos hsTorusX_baseU
    (parab_smul_baseU (-1)) vLeafEnd_ne vLeafEnd_exit.1 vLeafEnd_exit.2
  exact ⟨h, hreg, c, a, b, hab, hc, hT⟩

/-- **Instance of the hypothesis of `iterate_leafReturn` with `n = 1`** (`ζ = 1`, `P = parab 5`,
`v = [10 : 1]`, `GX.PosposLeaf.vFive_exit`). -/
theorem iterate_one_instance :
    ∃ hn : labelSeq 1 (PosposGlue.parab 5) vFive 1 ≠ baseU,
      (Surf one_pos 5).IsoFutLeafRel 1
        (i₂ one_pos 5 (ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5) vFive vFive_ne))
        (i₂ one_pos 5 (ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5) _ hn)) :=
  iterate_leafReturn one_pos hsTorusX_baseU (parab_smul_baseU 5) vFive_ne 1 fun k hk => by
    rw [show k = 0 by omega, labelSeq_zero]; exact vFive_exit

end PosposLeafEnds

end GX
