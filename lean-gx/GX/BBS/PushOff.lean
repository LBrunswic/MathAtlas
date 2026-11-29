import GX.BBS.PushOffLocal
import GX.BBS.ParticleStructure
import GX.BBS.FutPastConverseAll

/-!
# BBS § 6, time-like curves pushed off the particles, global form: at `κ = −1`, in a particle structure, two regular points related by the § 6 chronology inside an open set `U` are joined by one future time-like curve inside `U` meeting no singular point

Target `T-bbs-s6-pushoff` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no `\label`, so
nothing is marked; DEC-213 (widened: definitional choices, generalisation), DEC-214, DEC-267 (c),
DEC-272 (b)), on `T-bbs-s6-pushoff-local`, `T-bbs-s6-particle-structure`,
`T-bbs-futpast-converse` and `T-bbs-s6-timelike-causality`; route `papers/bbs/NOTES-3+1.md`
N15 § 1. Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.2441–2444. Imports the strict
`GX.BBS.PushOffLocal`, `GX.BBS.ParticleStructure` and `GX.BBS.FutPastConverseAll` only.
**0 `sorry`**, standard axioms only.

> Moreover, we also have $g_1 \prec g'$ on $M^\ast$. Hence any time-like curve
> for $g_1$ can be slightly perturbed to a time-like curve for $g'$
> avoiding the singular lines. (l.2441–2444)

## Main declarations

* **The global push-off** `GX.SingularChartStructure.pushOff` (DEC-272 (b), the conclusion of
  record): `κ = −1`, `hA : A.IsParticleStructure` (every cone angle), `U` any open set, `a`, `b`
  regular with `(A.adsParticleCausality hA).lt U a b` (a finite chain of time-like curves of
  record inside `U`, through singular points or not); then there is one curve `γ` with
  `A.IsCurve (KLt (−1)) γ`, `γ 0 = a`, `γ 1 = b`, and every `γ u` regular and in `U`
  (« `a ≪ b` in `M*` », DEC-267 (c)).
* **The two readings of « `≪` in `M*` » agree** (§ 5): `…pushOff_iff` (for regular `a`, `b`,
  `a ≪_U b` iff one regular time-like curve inside `U` joins them) and
  `…adsParticleCausality_lt_iff_regOpens` (`a ≪_U b` iff `a ≪_{U ∩ M*} b`, the chain relation of
  the curves with values in the regular part `A.regOpens`).
* **The local lemma (L\*)** (§ 3) `…IsParticleStructure.exists_isPushNbhd`: at every point `z` of an
  open `U` an open `V ∋ z` inside `U` (`GX.SingularChartStructure.IsPushNbhd`), regular if `z` is,
  with open local future and past `A.FutIn (KLt (−1)) V z`, `A.PastIn … V z` if `z` is singular,
  and such that every regular point of the local past (or `z`) is joined to every regular point
  of the local future (or `z`), not both `z`, by a regular time-like curve inside `U`. At a singular
  `z` it is `futIn_ball_eq_all` and `exists_pushOff_vertex` read through the vertex model.
* **Density** (§ 2) `…IsParticleStructure.exists_notMem_sing`: every non-empty open set meets the
  regular part (`exists_reg_page` read through a vertex model).
* **The covering** (§ 4): `GX.overlap_induction` (a property passed between parameters whose
  windows overlap holds on all of `[0, 1]`, by a supremum argument: no Lebesgue number, no finite
  subcover written out) and `…exists_regJoin_of_isCurve` (along one curve of record), then the
  chain by induction on `TransGen`.
* **Instances** (§ 6) `GX.exists_pushOff_instances_global`: in the model `e(𝔢(L))` of a time-like
  line (`DevData.isParticleStructure`), for the elliptic circles of cone angle `π` and `3π`, a
  regular `a ∈ e(ℍ⁻)` and a regular `b ∈ e(ℍ⁺)`, `a ≪_⊤ b` by the chain of two radial curves
  through the vertex (a singular point), and the regular time-like curve of `pushOff`.

## Hypothesis checklist

| BBS / DEC-272 (b) | here |
|---|---|
| « any time-like curve » (l.2443) | ✓ generalised: any finite chain of time-like curves of record (`IsCurve (KLt (−1))`) inside `U`, i.e. `(A.adsParticleCausality hA).lt U a b`, which contains the single curves |
| « for $g_1$ … for $g'$ » (l.2443–2444) | ⚠ no metric in the κ-layer (DEC-262 (b)): the curve of record before and after is the time-like curve of record of `A`; the perturbation of the metric is not modelled |
| « can be slightly perturbed » | ⚠ the curve stays in the given open `U` (every open set, so in every neighbourhood of the chain's support that is open); its uniform closeness to the given curve is not stated |
| « avoiding the singular lines » | ✓ every `γ u ∉ A.sing` |
| § 6's standing hypothesis (l.2276–2277) | ✓ `A.IsParticleStructure`, every cone angle (no `θ < 2π`) |
| the ends | ✓ `a`, `b` regular (DEC-267 (c): « `a ≪ b` in `M*` ») |

## SCOPE (disclosed)

* **(a) Readings** (DEC-267 (c), DEC-272 (b)): « `a ≪ b` in `M*` » is one regular time-like curve
  of record inside `U`; equivalently the chain relation inside `U ∩ M*` (`regOpens`), which is
  the precausality of the regular part (`…adsParticleCausality_lt_iff_regOpens`).
* **(b) The route** differs from N15 § 1, step C, in form only: the finite subcover and the
  ordering of the centres are replaced by `overlap_induction`, a supremum argument over `[0, 1]`
  which hands each pair of overlapping centres to the local lemma. The openness of the local
  future and past is used only at singular centres (where `futIn_ball_eq_all` gives it), so the
  weak point of N15 (openness at a regular `z`) does not arise: at a regular centre the
  intermediate point is regular already.
* **(c) Not here**: causal (`KLe`) curves; light-like and space-like lines; interactions; the
  closure lemma and the achronality consumer (T-bbs-s6-closure-achronal).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Relation NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A covering principle on `[0, 1]` -/

/-- **Overlap induction on `[0, 1]`**: if every parameter `t` carries a window of radius `η t > 0`,
`P 0` holds, and `P` passes from `t` to `t' > t` as soon as some `s ∈ ]t, t'[` lies in both
windows, then `P 1`. -/
theorem overlap_induction {P : ℝ → Prop} {η : ℝ → ℝ} (hη : ∀ t ∈ Icc (0 : ℝ) 1, 0 < η t)
    (h0 : P 0)
    (hstep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, P t → ∀ s, t < s → s < t' →
      s - t < η t → t' - s < η t' → P t') : P 1 := by
  set S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ P t} with hS
  have hne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hbdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set c := sSup S with hc
  have hc0 : 0 ≤ c := le_csSup hbdd ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  have hc1 : c ≤ 1 := csSup_le hne fun t ht => ht.1.2
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc0, hc1⟩
  have hPc : P c := by
    rcases hc0.eq_or_lt with e | hcpos
    · rw [← e]; exact h0
    have hec := hη c hcI
    obtain ⟨t, ⟨htI, hPt⟩, hct⟩ := exists_lt_of_lt_csSup hne (by linarith : c - η c < c)
    have htc : t ≤ c := le_csSup hbdd ⟨htI, hPt⟩
    rcases htc.eq_or_lt with e | htc
    · rw [← e]; exact hPt
    have het := hη t htI
    refine hstep t htI c hcI hPt (min (t + η t / 2) ((t + c) / 2)) (lt_min (by linarith)
      (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
      ((sub_le_sub_right (min_le_left _ _) t).trans_lt (by linarith)) ?_
    have : t < min (t + η t / 2) ((t + c) / 2) := lt_min (by linarith) (by linarith)
    linarith
  rcases hc1.eq_or_lt with e | hc1'
  · rw [← e]; exact hPc
  exfalso
  have hec := hη c hcI
  set t' := min (c + η c / 2) 1 with ht'
  have hct' : c < t' := lt_min (by linarith) hc1'
  have ht'I : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, min_le_right _ _⟩
  have het' := hη t' ht'I
  have hPt' : P t' := by
    refine hstep c hcI t' ht'I hPc (max ((c + t') / 2) (t' - η t' / 2))
      ((by linarith : c < (c + t') / 2).trans_le (le_max_left _ _))
      (max_lt (by linarith) (by linarith)) ?_ ?_
    · have : max ((c + t') / 2) (t' - η t' / 2) < t' := max_lt (by linarith) (by linarith)
      have : t' ≤ c + η c / 2 := min_le_left _ _
      linarith
    · have : t' - η t' / 2 ≤ max ((c + t') / 2) (t' - η t' / 2) := le_max_right _ _
      linarith
  have := le_csSup hbdd ⟨ht'I, hPt'⟩
  linarith

variable {M : Type*} [TopologicalSpace M]

/-- A sub-arc of a curve of record with values in `W` puts its end in the local future. -/
theorem SingularChartStructure.mem_futIn_of_subarc {κ : ℝ} {A : SingularKStructure κ M}
    {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} (hγ : A.IsCurve R γ) {W : Set M} {t s : ℝ}
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ 1) (hW : ∀ r ∈ Icc t s, γ r ∈ W) :
    γ s ∈ A.FutIn R W (γ t) ∧ γ t ∈ A.PastIn R W (γ s) := by
  have hc := hγ.comp_affine ht hts hs
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, γ (t + (s - t) * r) ∈ W := fun r hr =>
    hW _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have e0 : t + (s - t) * 0 = t := by ring
  have e1 : t + (s - t) * 1 = s := by ring
  exact ⟨⟨_, hc, hmem, by simp only [e0], by simp only [e1]⟩,
    ⟨_, hc, hmem, by simp only [e0], by simp only [e1]⟩⟩

/-- The window of a continuous curve at a parameter, inside an open set. -/
theorem exists_window {γ : ℝ → M} (hγ : ContinuousOn γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {W : Set M} (hW : IsOpen W) (htW : γ t ∈ W) :
    ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < η → γ s ∈ W := by
  have hN : γ ⁻¹' W ∈ 𝓝[Icc (0 : ℝ) 1] t := hγ t ht (hW.mem_nhds htW)
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hN
  refine ⟨η, hη, fun s hs hst => hsub ⟨?_, hs⟩⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact hst

namespace SingularChartStructure

variable {A : SingularKStructure (-1) M}

/-! ## 2. Regular joins and density -/

variable (A) in
/-- **`a` is joined to `b` by a regular time-like curve inside `U`**: a future time-like curve of
record from `a` to `b` all of whose points are regular and in `U`. -/
def RegJoin (U : Set M) (a b : M) : Prop :=
  ∃ γ, A.IsCurve (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ A.sing ∧ γ u ∈ U

/-- Regular joins concatenate (the junction is regular, `IsCurve.concat_klt_of_neg`). -/
theorem RegJoin.trans {U : Set M} {a b c : M} (h₁ : A.RegJoin U a b) (h₂ : A.RegJoin U b c) :
    A.RegJoin U a c := by
  obtain ⟨γ₁, hγ₁, h10, h11, hp₁⟩ := h₁
  obtain ⟨γ₂, hγ₂, h20, h21, hp₂⟩ := h₂
  have hb : b ∉ A.sing := h11 ▸ (hp₁ 1 ⟨zero_le_one, le_rfl⟩).1
  refine ⟨concatPath γ₁ γ₂, IsCurve.concat_klt_of_neg (by norm_num) hγ₁ hγ₂ (h11.trans h20.symm)
    (fun hl => hb (h11 ▸ hl.1)), by rw [concatPath_zero, h10], by rw [concatPath_one, h21],
    concatPath_forall (P := fun y => y ∉ A.sing ∧ y ∈ U) hp₁ hp₂⟩

/-- A local future or past inside a regular subset of `U` gives regular joins. -/
theorem regJoin_of_futIn {U V : Set M} (hV : ∀ y ∈ V, y ∉ A.sing ∧ y ∈ U) {z b : M}
    (hb : b ∈ A.FutIn (KLt (-1)) V z) : A.RegJoin U z b := by
  obtain ⟨γ, hγ, hγV, h0, h1⟩ := hb
  exact ⟨γ, hγ, h0, h1, fun u hu => hV _ (hγV u hu)⟩

theorem regJoin_of_pastIn {U V : Set M} (hV : ∀ y ∈ V, y ∉ A.sing ∧ y ∈ U) {z a : M}
    (ha : a ∈ A.PastIn (KLt (-1)) V z) : A.RegJoin U a z := by
  obtain ⟨γ, hγ, hγV, h0, h1⟩ := ha
  exact ⟨γ, hγ, h0, h1, fun u hu => hV _ (hγV u hu)⟩

/-- **Density of the regular part** in a particle structure: every open set `O` with a point
contains a regular point. -/
theorem IsParticleStructure.exists_notMem_sing (hA : A.IsParticleStructure) {O : Set M}
    (hO : IsOpen O) {x : M} (hx : x ∈ O) : ∃ y ∈ O, y ∉ A.sing := by
  by_cases hxs : x ∈ A.sing
  swap
  · exact ⟨x, hx, hxs⟩
  obtain ⟨L, _, C, Δ, ⟨φ, hxφ, hO', hφ⟩, hp⟩ := hA x hxs
  haveI : Nonempty L := C.nonempty
  have ht : IsOpen (φ.target ∩ φ.symm ⁻¹' O) := φ.isOpen_inter_preimage_symm hO
  have hxt : φ x ∈ φ.target ∩ φ.symm ⁻¹' O :=
    ⟨φ.map_source hxφ, by rw [mem_preimage, φ.left_inv hxφ]; exact hx⟩
  obtain ⟨ε, hε, hball⟩ := Susp.exists_ball_subset_of_isOpen ht hO' hxt
  obtain ⟨t, r, -, -, -, ⟨-, hmb⟩, hreg⟩ :=
    Δ.exists_reg_page hp true (Classical.arbitrary L) hε
  obtain ⟨hmt, hmO⟩ := hball hmb
  refine ⟨φ.symm _, hmO, fun hs => hreg ?_⟩
  have := (hφ.1 _ (φ.map_target hmt)).2 hs
  rwa [φ.right_inv hmt] at this

/-! ## 3. The local lemma (L*) -/

variable (A) in
/-- **A push-off neighbourhood of `z` in `U`** (N15 § 1, step A): an open `V ∋ z` inside `U`,
regular if `z` is, with open local future and past at `z` if `z` is singular, such that every
regular point of the local past of `z` in `V` (or `z` itself) is joined to every regular point of
the local future (or `z`), not both equal to `z`, by a regular time-like curve inside `U`. -/
def IsPushNbhd (U : Set M) (z : M) (V : Set M) : Prop :=
  IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ (z ∉ A.sing → ∀ y ∈ V, y ∉ A.sing) ∧
    (z ∈ A.sing → IsOpen (A.FutIn (KLt (-1)) V z) ∧ IsOpen (A.PastIn (KLt (-1)) V z)) ∧
    ∀ a b, a ∉ A.sing → b ∉ A.sing → (a ∈ A.PastIn (KLt (-1)) V z ∨ a = z) →
      (b ∈ A.FutIn (KLt (-1)) V z ∨ b = z) →
      (a ∈ A.PastIn (KLt (-1)) V z ∨ b ∈ A.FutIn (KLt (-1)) V z) → A.RegJoin U a b

/-- **The local lemma (L\*)** at every point of an open set, in a particle structure. -/
theorem IsParticleStructure.exists_isPushNbhd (hA : A.IsParticleStructure) {U : Set M}
    (hU : IsOpen U) {z : M} (hz : z ∈ U) : ∃ V, A.IsPushNbhd U z V := by
  by_cases hzs : z ∈ A.sing
  swap
  · -- a regular point: `V = U ∩ M*`
    have hV : ∀ y ∈ U ∩ A.singᶜ, y ∉ A.sing ∧ y ∈ U := fun y hy => ⟨hy.2, hy.1⟩
    refine ⟨U ∩ A.singᶜ, hU.inter A.isOpen_compl_sing, ⟨hz, hzs⟩, inter_subset_left,
      fun _ y hy => hy.2, fun h => absurd h hzs, fun a b _ _ ha hb hab => ?_⟩
    rcases ha with ha | rfl
    · have h1 := regJoin_of_pastIn hV ha
      rcases hb with hb | rfl
      · exact h1.trans (regJoin_of_futIn hV hb)
      · exact h1
    · rcases hb with hb | rfl
      · exact regJoin_of_futIn hV hb
      · rcases hab with hab | hab
        · exact regJoin_of_pastIn hV hab
        · exact regJoin_of_futIn hV hab
  -- a singular point: `V = φ⁻¹{r < δ}` in a vertex model
  obtain ⟨L, _, C, Δ, ⟨φ, hzφ, hO, hφ⟩, hp⟩ := hA z hzs
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε₀, hε₀, hball₀, hF⟩ := A.futIn_ball_eq_all hzφ hO hφ
  have ht : IsOpen (φ.target ∩ φ.symm ⁻¹' U) := φ.isOpen_inter_preimage_symm hU
  have hzt : φ z ∈ φ.target ∩ φ.symm ⁻¹' U :=
    ⟨φ.map_source hzφ, by rw [mem_preimage, φ.left_inv hzφ]; exact hz⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Susp.exists_ball_subset_of_isOpen ht hO hzt
  set ε := min ε₀ ε₁ with hε_def
  have hε : 0 < ε := lt_min hε₀ hε₁
  obtain ⟨δ', hδ', hpush⟩ := Δ.exists_pushOff_vertex hp hε
  set δ := min δ' ε with hδ_def
  have hδ : 0 < δ := lt_min hδ' hε
  have hδε₀ : δ ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hballU : ∀ y ∈ Susp.ball ε, y ∈ φ.target ∧ φ.symm y ∈ U := fun y hy =>
    hball₁ (Susp.ball_mono (min_le_right _ _) hy)
  obtain ⟨eF, eP⟩ := hF δ hδ hδε₀
  have hreg' : ∀ y ∈ φ.source, y ∉ A.sing → φ y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    fun y hy h hs => h ((hφ.1 y hy).1 hs)
  refine ⟨φ.source ∩ φ ⁻¹' Susp.ball δ, φ.isOpen_inter_preimage (Susp.isOpen_ball δ),
    ⟨hzφ, show (φ z).r < δ by rw [show (φ z).r = 0 from hO]; exact hδ⟩, fun y hy => ?_,
    fun h => absurd hzs h, fun _ => ?_, fun a b ha hb ha' hb' _ => ?_⟩
  · have h := (hballU _ (Susp.ball_mono (min_le_right _ _) hy.2)).2
    rwa [φ.left_inv hy.1] at h
  · rw [eF, eP]
    exact ⟨φ.isOpen_inter_preimage
        ((isOpen_suspCone (Δ.isOpen_hypPart_all true)).inter (Susp.isOpen_ball δ)),
      φ.isOpen_inter_preimage
        ((isOpen_suspCone (Δ.isOpen_hypPart_all false)).inter (Susp.isOpen_ball δ))⟩
  · have ha'' : a ∈ A.PastIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball δ) z := by
      rcases ha' with h | rfl
      · exact h
      · exact absurd hzs ha
    have hb'' : b ∈ A.FutIn (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball δ) z := by
      rcases hb' with h | rfl
      · exact h
      · exact absurd hzs hb
    rw [eP] at ha''
    rw [eF] at hb''
    obtain ⟨has, hac, hab⟩ := ha''
    obtain ⟨hbs, hbc, hbb⟩ := hb''
    obtain ⟨γ', hγ', h0, h1, hγp⟩ := hpush (φ a) ⟨hac, Susp.ball_mono (min_le_left _ _) hab⟩
      (φ b) ⟨hbc, Susp.ball_mono (min_le_left _ _) hbb⟩ (hreg' a has ha) (hreg' b hbs hb)
    have hT : ∀ u ∈ Icc (0 : ℝ) 1, γ' u ∈ φ.target := fun u hu => (hballU _ (hγp u hu).2).1
    refine ⟨φ.symm ∘ γ', A.isCurve_of_model hφ (isKInvariant_klt _) hγ' hT, ?_, ?_,
      fun u hu => ⟨fun hs => ?_, (hballU _ (hγp u hu).2).2⟩⟩
    · simp only [Function.comp_apply]; rw [h0, φ.left_inv has]
    · simp only [Function.comp_apply]; rw [h1, φ.left_inv hbs]
    · have := (hφ.1 _ (φ.map_target (hT u hu))).2 hs
      rw [φ.right_inv (hT u hu)] at this
      exact (hγp u hu).1 this

/-! ## 4. Along one curve, along a chain -/

/-- **Along one curve of record inside `U`**: for a family of push-off neighbourhoods `N`, every
regular `a` of the local past of `γ 0` (or `γ 0`) is joined, or equal, to some regular point of
the local past of `γ 1` (or `γ 1`). -/
theorem IsParticleStructure.exists_regJoin_of_isCurve (hA : A.IsParticleStructure) {U : Set M}
    {N : M → Set M} (hN : ∀ z ∈ U, A.IsPushNbhd U z (N z)) {γ : ℝ → M}
    (hγ : A.IsCurve (KLt (-1)) γ) (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) {a : M} (ha : a ∉ A.sing)
    (ha' : a ∈ A.PastIn (KLt (-1)) (N (γ 0)) (γ 0) ∨ a = γ 0) :
    ∃ w, w ∉ A.sing ∧ (w ∈ A.PastIn (KLt (-1)) (N (γ 1)) (γ 1) ∨ w = γ 1) ∧
      (w = a ∨ A.RegJoin U a w) := by
  have hwin : ∀ t ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < η → γ s ∈ N (γ t) :=
    fun t ht => exists_window hγ.1 ht (hN _ (hγU t ht)).1 (hN _ (hγU t ht)).2.1
  choose! η hη hηN using hwin
  refine overlap_induction (P := fun t => ∃ w, w ∉ A.sing ∧
    (w ∈ A.PastIn (KLt (-1)) (N (γ t)) (γ t) ∨ w = γ t) ∧ (w = a ∨ A.RegJoin U a w)) hη
    ⟨a, ha, ha', Or.inl rfl⟩ ?_
  rintro t ht t' ht' ⟨w, hw, hwP, hwa⟩ s hts hst' hηt hηt'
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht'.2]⟩
  have hNt := hN _ (hγU t ht)
  have hNt' := hN _ (hγU t' ht')
  -- `γ s` lies in the local future of `γ t` and in the local past of `γ t'`
  have hF : γ s ∈ A.FutIn (KLt (-1)) (N (γ t)) (γ t) :=
    (mem_futIn_of_subarc hγ ht.1 hts hsI.2 fun r hr => hηN t ht r
      ⟨by linarith [ht.1, hr.1], by linarith [hsI.2, hr.2]⟩
      (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])).1
  have hP : γ s ∈ A.PastIn (KLt (-1)) (N (γ t')) (γ t') :=
    (mem_futIn_of_subarc hγ hsI.1 hst' ht'.2 fun r hr => hηN t' ht' r
      ⟨by linarith [hsI.1, hr.1], by linarith [ht'.2, hr.2]⟩
      (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])).2
  have hmemF : ∀ {V : Set M} {z y : M}, y ∈ A.FutIn (KLt (-1)) V z → y ∈ V := by
    rintro V z y ⟨c, -, hc, -, rfl⟩
    exact hc 1 ⟨zero_le_one, le_rfl⟩
  have hmemP : ∀ {V : Set M} {z y : M}, y ∈ A.PastIn (KLt (-1)) V z → y ∈ V := by
    rintro V z y ⟨c, -, hc, rfl, -⟩
    exact hc 0 ⟨le_rfl, zero_le_one⟩
  -- a regular point `w'` of both
  obtain ⟨w', hw'F, hw'P, hw'⟩ : ∃ w', w' ∈ A.FutIn (KLt (-1)) (N (γ t)) (γ t) ∧
      w' ∈ A.PastIn (KLt (-1)) (N (γ t')) (γ t') ∧ w' ∉ A.sing := by
    by_cases hys : γ s ∈ A.sing
    swap
    · exact ⟨γ s, hF, hP, hys⟩
    have hzt : γ t ∈ A.sing := by
      by_contra h
      exact hNt.2.2.2.1 h _ (hmemF hF) hys
    have hzt' : γ t' ∈ A.sing := by
      by_contra h
      exact hNt'.2.2.2.1 h _ (hmemP hP) hys
    obtain ⟨y, ⟨hyF, hyP⟩, hy⟩ := hA.exists_notMem_sing
      ((hNt.2.2.2.2.1 hzt).1.inter (hNt'.2.2.2.2.1 hzt').2) ⟨hF, hP⟩
    exact ⟨y, hyF, hyP, hy⟩
  have hj : A.RegJoin U w w' := hNt.2.2.2.2.2 w w' hw hw' hwP (Or.inl hw'F) (Or.inr hw'F)
  refine ⟨w', hw', Or.inl hw'P, Or.inr ?_⟩
  rcases hwa with rfl | hwa
  · exact hj
  · exact hwa.trans hj

/-- **Along a chain** of curves of record inside `U`. -/
theorem IsParticleStructure.exists_regJoin_of_transGen (hA : A.IsParticleStructure) {U : Set M}
    {N : M → Set M} (hN : ∀ z ∈ U, A.IsPushNbhd U z (N z)) {x y : M}
    (h : TransGen (CurveJoin (A.IsCurve (KLt (-1))) U) x y) {a : M} (ha : a ∉ A.sing)
    (ha' : a ∈ A.PastIn (KLt (-1)) (N x) x ∨ a = x) :
    ∃ w, w ∉ A.sing ∧ (w ∈ A.PastIn (KLt (-1)) (N y) y ∨ w = y) ∧ (w = a ∨ A.RegJoin U a w) := by
  induction h with
  | single hc =>
    obtain ⟨γ, hγ, hγU, h0, h1⟩ := hc
    subst h0 h1
    exact hA.exists_regJoin_of_isCurve hN hγ hγU ha ha'
  | tail _ hc ih =>
    obtain ⟨w, hw, hwP, hwa⟩ := ih
    obtain ⟨γ, hγ, hγU, h0, h1⟩ := hc
    subst h0 h1
    obtain ⟨w', hw', hw'P, hw'a⟩ := hA.exists_regJoin_of_isCurve hN hγ hγU hw hwP
    refine ⟨w', hw', hw'P, ?_⟩
    rcases hw'a with rfl | hw'a
    · exact hwa
    · rcases hwa with rfl | hwa
      · exact Or.inr hw'a
      · exact Or.inr (hwa.trans hw'a)

/-! ## 5. The global push-off -/

/-- **The global push-off** (l.2441–2444; DEC-272 (b), DEC-267 (c); `κ = −1`, a particle
structure, every cone angle, every open `U`): two regular points `a ≪_U b` for the § 6
Causality are joined by one future time-like curve of record inside `U` meeting no singular
point. -/
theorem pushOff (hA : A.IsParticleStructure) {U : TopologicalSpace.Opens M} {a b : M}
    (ha : a ∉ A.sing) (hb : b ∉ A.sing) (h : (A.adsParticleCausality hA).lt U a b) :
    ∃ γ, A.IsCurve (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
      ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ A.sing ∧ γ u ∈ U := by
  have h' : TransGen (CurveJoin (A.IsCurve (KLt (-1))) U) a b := h
  have hU : IsOpen (U : Set M) := U.isOpen
  -- the push-off neighbourhoods, chosen once
  have hex : ∀ z, ∃ V, z ∈ (U : Set M) → A.IsPushNbhd U z V := fun z => by
    by_cases hz : z ∈ (U : Set M)
    · obtain ⟨V, hV⟩ := hA.exists_isPushNbhd hU hz
      exact ⟨V, fun _ => hV⟩
    · exact ⟨∅, fun h => absurd h hz⟩
  choose N hN using hex
  have hN' : ∀ z ∈ (U : Set M), A.IsPushNbhd U z (N z) := fun z hz => hN z hz
  -- split off a regular initial arc of the first curve
  obtain ⟨c, ⟨γ₁, hγ₁, hγ₁U, h10, h11⟩, hcb⟩ := TransGen.head'_iff.1 h'
  have haU : a ∈ (U : Set M) := h10 ▸ hγ₁U 0 ⟨le_rfl, zero_le_one⟩
  have hNa := hN' a haU
  have hregN : ∀ y ∈ N a, y ∉ A.sing ∧ y ∈ (U : Set M) :=
    fun y hy => ⟨hNa.2.2.2.1 ha y hy, hNa.2.2.1 hy⟩
  obtain ⟨η, hη, hηN⟩ := exists_window hγ₁.1 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    hNa.1 (by rw [h10]; exact hNa.2.1)
  set s₀ := min (η / 2) (1 / 2) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by linarith) (by norm_num)
  have hs₀1 : s₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs₀η : s₀ < η := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨hF₀, -⟩ := mem_futIn_of_subarc hγ₁ le_rfl hs₀0 hs₀1.le fun r hr => hηN r
    ⟨hr.1, hr.2.trans hs₀1.le⟩ (by rw [sub_zero, abs_of_nonneg hr.1]; linarith [hr.2])
  rw [h10] at hF₀
  have hj₀ : A.RegJoin U a (γ₁ s₀) := regJoin_of_futIn hregN hF₀
  have hs₀reg : γ₁ s₀ ∉ A.sing := by
    obtain ⟨c', -, hc', -, e⟩ := hF₀
    exact (hregN _ (e ▸ hc' 1 ⟨zero_le_one, le_rfl⟩)).1
  -- the rest of the chain, from the regular `γ₁ s₀`
  have hrest : TransGen (CurveJoin (A.IsCurve (KLt (-1))) U) (γ₁ s₀) b := by
    refine TransGen.head' ⟨fun r => γ₁ (s₀ + (1 - s₀) * r), hγ₁.comp_affine hs₀0.le hs₀1 le_rfl,
      fun r hr => hγ₁U _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩, by simp, ?_⟩ hcb
    simp only [mul_one, add_sub_cancel]
    exact h11
  obtain ⟨w, hw, hwP, hwa⟩ := hA.exists_regJoin_of_transGen hN' hrest hs₀reg (Or.inr rfl)
  have hbU : b ∈ (U : Set M) := transGen_curveJoin_mem_right h'
  have hNb := hN' b hbU
  have hregNb : ∀ y ∈ N b, y ∉ A.sing ∧ y ∈ (U : Set M) :=
    fun y hy => ⟨hNb.2.2.2.1 hb y hy, hNb.2.2.1 hy⟩
  have haw : A.RegJoin U a w := by
    rcases hwa with rfl | hwa
    · exact hj₀
    · exact hj₀.trans hwa
  rcases hwP with hwP | rfl
  · exact haw.trans (regJoin_of_pastIn hregNb hwP)
  · exact haw

/-- **The single-curve reading is the chain reading**, for regular ends. -/
theorem pushOff_iff (hA : A.IsParticleStructure) {U : TopologicalSpace.Opens M} {a b : M}
    (ha : a ∉ A.sing) (hb : b ∉ A.sing) :
    (A.adsParticleCausality hA).lt U a b ↔ ∃ γ, A.IsCurve (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
      ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ A.sing ∧ γ u ∈ U := by
  refine ⟨A.pushOff hA ha hb, fun ⟨γ, hγ, h0, h1, hp⟩ => ?_⟩
  exact TransGen.single ⟨γ, hγ, fun u hu => (hp u hu).2, h0, h1⟩

/-- **« `≪` in `M*` » as the chronology of the regular part**: for regular ends, `a ≪_U b` iff
`a ≪_{U ∩ M*} b`. -/
theorem adsParticleCausality_lt_iff_regOpens (hA : A.IsParticleStructure)
    {U : TopologicalSpace.Opens M} {a b : M} (ha : a ∉ A.sing) (hb : b ∉ A.sing) :
    (A.adsParticleCausality hA).lt U a b ↔ (A.adsParticleCausality hA).lt (U ⊓ A.regOpens) a b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨γ, hγ, h0, h1, hp⟩ := A.pushOff hA ha hb h
    exact TransGen.single ⟨γ, hγ, fun u hu => ⟨(hp u hu).2, (hp u hu).1⟩, h0, h1⟩
  · exact (A.adsParticleCausality hA).lt_mono inf_le_left h

end SingularChartStructure

/-! ## 6. Instances -/

/-- **The hypotheses met through the vertex**, in the model `e(𝔢(L))` of a time-like line: a
regular `a ∈ e(ℍ⁻)` and a regular `b ∈ e(ℍ⁺)`, `a ≪_⊤ b` by a chain whose junction is the
vertex `x₀`, a singular point (`a ∈ I⁻(x₀)`, `b ∈ I⁺(x₀)`), and the regular time-like curve of `pushOff`, which avoids it. -/
theorem GammaLinkCircle.DevData.exists_pushOff_global {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    ∃ (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure) (a b : Susp (BiSusp L)),
      a ∈ suspCone (Δ.hypPart false) ∧ b ∈ suspCone (Δ.hypPart true) ∧
      a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).lt ⊤ a b ∧
      (∃ x₀ ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing,
        a ∈ (Δ.liftedSusp.kSuspStructure (-1)).chronPast x₀ ∧
        b ∈ (Δ.liftedSusp.kSuspStructure (-1)).chronFuture x₀) ∧
      ∃ γ, (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
        ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  haveI : Nonempty L := C.nonempty
  have hA := Δ.isParticleStructure (-1) hp
  obtain ⟨ta, ra, -, -, -, ⟨ha, -⟩, ha'⟩ := Δ.exists_reg_page hp false (Classical.arbitrary L)
    (one_pos : (0 : ℝ≥0) < 1)
  obtain ⟨tb, rb, -, -, -, ⟨hb, -⟩, hb'⟩ := Δ.exists_reg_page hp true (Classical.arbitrary L)
    (one_pos : (0 : ℝ≥0) < 1)
  set x₀ : Susp (BiSusp L) := Susp.mk (BiSusp.north L, 0)
  have hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  have hP := Δ.chronPast_subset_structure (κ := -1) x₀ (by rw [Δ.chronPast_vertex hx₀]; exact ha)
  have hF := Δ.chronFuture_subset_structure (κ := -1) x₀ (by rw [Δ.chronFuture_vertex hx₀]; exact hb)
  have hjun : ∃ x₀ ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing,
      _ ∈ (Δ.liftedSusp.kSuspStructure (-1)).chronPast x₀ ∧
      _ ∈ (Δ.liftedSusp.kSuspStructure (-1)).chronFuture x₀ :=
    ⟨x₀, Δ.mem_sing_of_mem_O hx₀, hP, hF⟩
  obtain ⟨γ₁, hγ₁, h10, h11⟩ := hP
  obtain ⟨γ₂, hγ₂, h20, h21⟩ := hF
  have hlt : ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).lt ⊤ _ _ :=
    TransGen.tail (TransGen.single ⟨γ₁, hγ₁, fun _ _ => trivial, h10, h11⟩)
      ⟨γ₂, hγ₂, fun _ _ => trivial, h20, h21⟩
  obtain ⟨γ, hγ, h0, h1, hγp⟩ := (Δ.liftedSusp.kSuspStructure (-1)).pushOff hA ha' hb' hlt
  exact ⟨hA, _, _, ha, hb, ha', hb', hlt, hjun, γ, hγ, h0, h1, fun u hu => (hγp u hu).1⟩

/-- **Instances**: the elliptic circles of cone angle `π` (massive) and `3π` (beyond the massive
class). -/
theorem exists_pushOff_instances_global : ∀ θ ∈ ({Real.pi, 3 * Real.pi} : Set ℝ),
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = θ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
      ∃ (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure) (a b : Susp (BiSusp L)),
        a ∈ suspCone (Δ.hypPart false) ∧ b ∈ suspCone (Δ.hypPart true) ∧
        a ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        b ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).lt ⊤ a b ∧
        (∃ x₀ ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing,
          a ∈ (Δ.liftedSusp.kSuspStructure (-1)).chronPast x₀ ∧
          b ∈ (Δ.liftedSusp.kSuspStructure (-1)).chronFuture x₀) ∧
        ∃ γ, (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) γ ∧ γ 0 = a ∧ γ 1 = b ∧
          ∀ u ∈ Icc (0 : ℝ) 1, γ u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  rintro θ (rfl | rfl)
  · obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
    obtain ⟨Δ⟩ := C.nonempty_devData
    have hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
    exact ⟨L, inferInstance, C, Δ, hθ, hp, Δ.exists_pushOff_global hp⟩
  · obtain ⟨L, _, C, hpC, hθ, -⟩ := HSCheminsing.exists_mass_neg minkQ_pole_neg
    obtain ⟨Δ⟩ := C.nonempty_devData
    have hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
    exact ⟨L, inferInstance, C, Δ, hθ, hp, Δ.exists_pushOff_global hp⟩

end GX
