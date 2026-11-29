import GX.BBS.HSModel
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The κ-family of model spacetimes behind `e(Σ)` (DEC-214): `X_κ`, its group, the stabiliser of `p₀` as `SO₀(1,d)`, and the radial structure `e(v)`, `e(U)`, `e(HSᵈ) = E_κ(p₀)`

Target `T-bbs-kappa-model` (`roadmap/roadmap.toml`, kind `research`; DEC-214). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.381–385 (AdS₃) and l.626–638 (the suspension's radial
structure). No ledger label is anchored here: this is the model the κ-family suspension
(`T-bbs-layer-home`) is built on.

> The Anti-de Sitter $AdS_3$ space is defined as the locus in $\R^{2,2}$ of points where the
> quadratic form takes the value $-1$, endowed with the Lorentz metric induced by $q_{2,2}$.
> (l.383–385)
>
> for any $v$ in $\HS^2 \approx L(p)$, let $r(v)$ be the geodesic ray issued from $p$ tangent to
> $v$. If $v$ lies in the closure of $\dS^2$, defines $e(v) := r(v)$; if $v$ lies in $\HH^2_\pm$,
> let $e(v)$ be the portion of $r(v)$ between $p$ and the first conjugate point $p^\pm$.
> for any open subset $U$ in $\HS^2$, let $e(U)$ be the union of all $e(v)$ for $v$ in $U$.
> (l.629–633)
>
> Observe that $e(U) \setminus \{ p \}$ is an open domain in $\uAdS_3$, and that $e(\HS^2)$ is
> the intersection $E(p)$ between the future of the first conjugate point in the past and the
> past of the first conjugate point in the future (l.636–638)
>
> But $\SO_0(1,2)$ can be considered as the group of isometries of $\AdS_3$ fixing $p$. (l.647–648)

## Main declarations (DEC-214: one κ-parametrised construction; κ any real, d any dimension)

* **The model.** `GX.kModel κ d = {(x₀, w) ∈ ℝ × ℝ^{1,d} : x₀² + κ Q(w) = 1}` (`GX.kForm`), with
  base point `GX.kBase d = (1, 0)` and the metric `GX.kMetric κ v = v₀²/κ + Q(v_w)` on tangent
  vectors (`GX.kPolar κ p v = 0`), i.e. `F_κ/κ` for `κ ≠ 0` (`GX.kappa_mul_kMetric`). At `κ = −1`
  it is AdS (`GX.mem_kModel_neg_one_iff`: `−x₀² + Q(w) = −1`, `q_{2,d}`); at `κ = 0` its sheet
  `x₀ = 1` is `E^{1,d}` (`GX.kE_zero`, `GX.kEZeroHomeo`).
* **The group.** `GX.kGroup κ d`: linear automorphisms of `ℝ × ℝ^{1,d}` preserving `F_κ`, the
  metric of `X_κ`, `det = 1` and the time orientation `GX.IsKFuture` (the Killing field of the
  `(x₀, t)`-rotation for `κ < 0`, `∂_t` for `κ ≥ 0`, `GX.kTime`); a group because a causal
  tangent vector with `kTime = 0` is `0` (`GX.eq_zero_of_kTime_eq_zero`).
* **The stabiliser is `SO₀(1,d)`.** `GX.kLorentz κ d : lorentz d ≃* GX.kStab κ d`,
  `A ↦ diag(1, A)` (`GX.kLin`): every element of `kGroup κ d` fixing `p₀` is `diag(1, A)` with
  `A ∈ SO₀(1,d)` (`GX.exists_kLin_of_mem_kStab`), acting on `T_{p₀}X_κ ≃ ℝ^{1,d}`
  (`GX.kTangentEquiv`, isometric: `GX.kMetric_kTangentEquiv_symm`) as `A`
  (`GX.kTangentEquiv_kLin`); so the link of `p₀` is `HSᵈ = GX.HS d` with `GX.hsAction`
  (`GX.kLink : S(T_{p₀}X_κ) ≃ₜ HSᵈ`).
* **The exponential map** `GX.kExp κ w = (c(κQ(w)), s(κQ(w)) w)` (`GX.kC`, `GX.kS`, the even
  entire functions `cos √z` and `sin √z / √z`), `SO₀(1,d)`-equivariant (`GX.kExp_lorentz`); its
  radial curves are geodesics of the quadric (`GX.kGeodesic_hasDerivAt`: `γ'' = −κQ(σ) γ`,
  `γ(0) = p₀`, `γ'(0) = (0, σ)`), with normal Jacobi function `GX.kJac` (`j'' = −κQ(σ) j`,
  `GX.hasDerivAt_kJac`). **`E_κ(p₀) = exp_κ {κQ(w) < π²} = {p ∈ X_κ : x₀ > −1}`**
  (`GX.kExp_image_kDom`), `exp_κ` injective there (`GX.kExp_injOn`).
* **The rays.** `GX.kRay κ σ` is the radial geodesic up to its first conjugate point, excluded
  (`GX.kRay_eq_beforeConjugate`); `GX.kSusp κ U = ⋃_{σ ∈ U} e(σ)`; **`e(HSᵈ) = E_κ(p₀)`**
  (`GX.kSusp_univ`); **`e(U) ∖ {p₀}` is open in `X_κ`** for `U` open (`GX.isOpen_kSusp_diff`),
  through `GX.mem_kSusp_diff_iff`; `diag(1,A)` sends `e(U)` to `e(A·U)` (`GX.kLin_image_kSusp`).
* **Instances.** `κ = −1`: for `Q(σ) < 0` (`σ ∈ ℍᵈ±`) `e(σ)` runs from `p₀` towards the first
  conjugate point `−p₀`, which it does not contain, and contains no conjugate point
  (`GX.kRay_neg_one_timelike`, `GX.isKConjugate_neg_one_iff`, `GX.kExp_neg_one_first_conjugate`,
  `GX.tendsto_kExp_neg_one_first_conjugate`); for `Q(σ) ≥ 0` (`σ` in the closure of `dSᵈ`) it is
  the whole ray (`GX.kRay_neg_one_of_mem_closure_deSitter`). `κ = 0`: every `e(σ)` is the whole ray, `e(HSᵈ)`
  is the sheet `{1} × ℝ^{1,d} ≃ E^{1,d}`, `SO₀(1,d)` acting linearly, and `Isom(E^{1,d})` sits in
  `kGroup 0 d` (`GX.kOfIsom`). Elements beyond the stabiliser: `−id` for `κ ≤ 0`, `d` even
  (`GX.neg_mem_kGroup`), and the AdS time rotations (`GX.kRot_mem_kGroup`, moving `p₀` along a time-like geodesic: `GX.kRot_kBase`).
* **The closed-segment reading fails** (l.632 « between p and the first conjugate point »): with
  the endpoint `−p₀` included, `e(HSᵈ) ∖ {p₀}` is not open in AdS (`GX.closedSegment_not_isOpen`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `AdS₃ = {q_{2,2} = −1} ⊂ ℝ^{2,2}` with the induced metric (l.383–385) | ✓ `kModel (−1) 2` (`mem_kModel_neg_one_iff`), metric `kMetric (−1) = q_{2,2}` on tangent vectors |
| `Isom₀(AdS₃)` (l.393–399) | ⚠ reading: `kGroup (−1) d`, the linear isometries with `det = 1` keeping the time orientation (no topology at the pin; see SCOPE (a)) |
| « `SO₀(1,2)` … the isometries fixing `p` » (l.647–648) | ✓ `kLorentz`: the stabiliser of `p₀` is `SO₀(1,d)`, acting on `T_{p₀}` as `A` |
| `HS² ≈ L(p)` (l.629) | ✓ `kTangentEquiv`: `T_{p₀}X_κ ≃ ℝ^{1,d}` isometrically and equivariantly, so `L(p₀) = S(T_{p₀}) = HSᵈ` |
| `r(v)` « the geodesic ray issued from p tangent to v » (l.629–630) | ✓ `s ↦ kExp κ (s σ)`, `s ≥ 0`: solves the geodesic equation of the quadric (`kGeodesic_hasDerivAt`) |
| « first conjugate point » (l.631–632) | ✓ first positive zero of the normal Jacobi function `kJac` (`IsKConjugate`) |
| `e(v)` « between p and the first conjugate point » (l.631–632) | ⚠ reading: the conjugate point excluded (forced by l.636: `closedSegment_not_isOpen`) |
| `e(U) ∖ {p}` open (l.636) | ✓ `isOpen_kSusp_diff`, in `X_κ` (in AdS, not `uAdS`: SCOPE (b)) |
| `e(HS²) = E(p)` (l.637–638) | ⚠ reading: `kSusp_univ`, `e(HSᵈ) = E_κ(p₀)` with `E(p)` of record `E_{−1}(p₀) = {x₀ > −1} ∩ X_κ` in the quadric; `I⁺(p⁻) ∩ I⁻(p⁺)` in `uAdS` not formalized (SCOPE (b)) |

## SCOPE (disclosed)

* **(a) The group.** `kGroup κ d` is defined algebraically (linear, `F_κ`- and metric-preserving,
  `det = 1`, time-orientation preserving); that it is the identity component of `Isom(X_κ)` is not
  proved (no topology on these groups at the pin; the same situation as `lorentz d` in
  `GX.BBS.HSModel`, SCOPE (b)). Transitivity on `X_κ` is not proved; the elements outside the
  stabiliser proved to lie in it are the AdS time rotations, `−id` (κ ≤ 0, d even) and, at
  `κ = 0`, `Isom(E^{1,d})`. At `κ = 0`, `X_0` has the two sheets `x₀ = ±1` and `−id` swaps them;
  `E_0(p₀)` is the sheet `x₀ = 1`.
* **(b) AdS versus uAdS.** The paper's `e(U)` lives in the universal cover `uAdS₃` and `E(p)` is
  `I⁺(p⁻) ∩ I⁻(p⁺)` there. Here everything is in the quadric: `E_{−1}(p₀) = {x₀ > −1}` embeds in
  AdS (both first conjugate points `p^±` project to `−p₀`, excluded), and the causal description
  `I⁺(p⁻) ∩ I⁻(p⁺)` is not formalized (no causal structure on AdS at the pin).
* **(c) κ = 1.** The construction is uniform in `κ`; at `κ > 0` (dS) the roles swap: the
  space-like rays reach a conjugate point and the time-like ones do not
  (`kRay_eq_beforeConjugate` covers it), so l.629–632's case split is the `κ ≤ 0` picture.
* **(d) Jacobi fields.** The normal Jacobi fields along `s ↦ kExp κ (s σ)` vanishing at `0` are
  `kJac (κQ(σ)) s · E` with `E` parallel: here `kJac` is defined and proved to solve
  `j'' = −κQ(σ) j`, `j(0) = 0`, `j'(0) = 1`, the Jacobi equation in constant curvature `κ`; the
  Levi-Civita connection of `X_κ` itself is not formalized.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal
`51cbb00` (`Causal.Flat.Form`, through `GX.BBS.HSModel`).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

variable {d : ℕ}

/-! ### The ambient space and the form `F_κ` -/

/-- The ambient space `ℝ × ℝ^{1,d}` of the κ-model. -/
abbrev KAmb (d : ℕ) : Type := ℝ × Causal.Minkowski d

/-- **The form** `F_κ(x₀, w) = x₀² + κ Q(w)`. -/
def kForm (κ : ℝ) (p : KAmb d) : ℝ := p.1 ^ 2 + κ * Causal.Flat.minkQ p.2

/-- Its polar form `B_κ(p, q) = p₀q₀ + κ ⟨p_w, q_w⟩`. -/
def kPolar (κ : ℝ) (p q : KAmb d) : ℝ := p.1 * q.1 + κ * Causal.Flat.minkB p.2 q.2

/-- **The model space** `X_κ = {F_κ = 1}`: AdS at `κ = −1`, `E^{1,d}` (two sheets) at `κ = 0`,
dS at `κ = 1`. -/
def kModel (κ : ℝ) (d : ℕ) : Set (KAmb d) := {p | kForm κ p = 1}

/-- The base point `p₀ = (1, 0)`. -/
def kBase (d : ℕ) : KAmb d := (1, 0)

/-- **The metric** of `X_κ` on a tangent vector: `v₀²/κ + Q(v_w)`, i.e. `F_κ(v)/κ` for `κ ≠ 0`,
and `Q(v_w)` at `κ = 0` (where tangent vectors have `v₀ = 0`). -/
def kMetric (κ : ℝ) (v : KAmb d) : ℝ := v.1 ^ 2 / κ + Causal.Flat.minkQ v.2

/-- **The time function** of a tangent vector `v` at `p`, `x₀ v_t − v₀ t` for `κ ≤ 0`, `v_t` for
`κ > 0`. For `κ < 0` it is a positive multiple of `−B_κ(v, J(p))`, `J(p) = (κ t, x₀ e_t)` the
Killing field of the `(x₀, t)`-rotation, time-like on `X_κ`; at `κ = 0` it is `x₀ v_t`, the
field `∂_t` on each sheet `x₀ = ±1` (there `B_0(v, J) = 0` and `J` is a translation); for
`κ > 0` it is the `t`-component (`∂_t`). -/
def kTime (κ : ℝ) (p v : KAmb d) : ℝ :=
  if κ ≤ 0 then p.1 * v.2.1 - v.1 * p.2.1 else v.2.1

/-- A future causal tangent vector: `kMetric ≤ 0` and `kTime ≥ 0`. -/
def IsKFuture (κ : ℝ) (p v : KAmb d) : Prop := kMetric κ v ≤ 0 ∧ 0 ≤ kTime κ p v

theorem kBase_mem (κ : ℝ) : kBase d ∈ kModel κ d := by
  simp [kModel, kForm, kBase]

theorem kPolar_eq (κ : ℝ) (p q : KAmb d) :
    kPolar κ p q = (kForm κ (p + q) - kForm κ p - kForm κ q) / 2 := by
  simp only [kPolar, kForm, Causal.Flat.minkQ, Causal.Flat.minkB, Prod.fst_add, Prod.snd_add,
    norm_add_sq_real]
  ring

theorem kappa_mul_kMetric {κ : ℝ} (hκ : κ ≠ 0) (v : KAmb d) : κ * kMetric κ v = kForm κ v := by
  simp only [kMetric, kForm]
  field_simp

/-- **AdS** (l.383–385): `X_{−1} = {q_{2,d} = −1}`, `q_{2,d}(x₀, t, x) = −x₀² − t² + ‖x‖²`. -/
theorem mem_kModel_neg_one_iff {p : KAmb d} :
    p ∈ kModel (-1) d ↔ -p.1 ^ 2 + Causal.Flat.minkQ p.2 = -1 := by
  simp only [kModel, kForm, mem_setOf_eq]
  constructor <;> intro h <;> linarith

/-- On tangent vectors of AdS the metric is `q_{2,d}`. -/
theorem kMetric_neg_one (v : KAmb d) : kMetric (-1) v = -v.1 ^ 2 + Causal.Flat.minkQ v.2 := by
  simp only [kMetric, div_neg, div_one]

/-- **The nondegeneracy of the time orientation**: a causal tangent vector at a point of `X_κ`
with `kTime = 0` is `0`. -/
theorem eq_zero_of_kTime_eq_zero {κ : ℝ} {p v : KAmb d} (hp : p ∈ kModel κ d)
    (ht : kPolar κ p v = 0) (hm : kMetric κ v ≤ 0) (hθ : kTime κ p v = 0) : v = 0 := by
  obtain ⟨x0, t, wx⟩ := p
  obtain ⟨v0, vt, vx⟩ := v
  simp only [kModel, kForm, mem_setOf_eq, Causal.Flat.minkQ] at hp
  simp only [kPolar, Causal.Flat.minkB] at ht
  simp only [kMetric, Causal.Flat.minkQ] at hm
  have hA := sq_nonneg ‖wx‖
  have hB := sq_nonneg ‖vx‖
  have hCS : inner ℝ wx vx ^ 2 ≤ ‖wx‖ ^ 2 * ‖vx‖ ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
      (le_of_abs_le (abs_real_inner_le_norm _ _))
  suffices h : v0 = 0 ∧ vt = 0 ∧ ‖vx‖ = 0 by
    obtain ⟨h0, h1, h2⟩ := h
    simp only [Prod.mk_eq_zero]
    exact ⟨h0, h1, norm_eq_zero.1 h2⟩
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · simp only [kTime, if_pos hκ.le] at hθ
    have hm' : 0 ≤ v0 ^ 2 + κ * (-vt ^ 2 + ‖vx‖ ^ 2) := by
      have h1 := mul_le_mul_of_nonpos_left hm hκ.le
      rw [mul_zero, mul_add, mul_div_cancel₀ _ hκ.ne] at h1
      exact h1
    set I := inner ℝ wx vx
    set N := v0 ^ 2 - κ * vt ^ 2
    have e1 : x0 * v0 - κ * t * vt = -(κ * I) := by linear_combination ht
    have e2 : x0 ^ 2 - κ * t ^ 2 = 1 - κ * ‖wx‖ ^ 2 := by linear_combination hp
    have key : κ ^ 2 * I ^ 2 = (1 - κ * ‖wx‖ ^ 2) * N := by
      have hid : (x0 * v0 - κ * t * vt) ^ 2 - κ * (x0 * vt - v0 * t) ^ 2 =
          (x0 ^ 2 - κ * t ^ 2) * (v0 ^ 2 - κ * vt ^ 2) := by ring
      rw [e1, e2, hθ] at hid
      linear_combination hid
    have hN : -κ * ‖vx‖ ^ 2 ≤ N := by simp only [N]; linarith
    have hκA : 0 ≤ -κ * ‖wx‖ ^ 2 := mul_nonneg (by linarith) hA
    have h3 := mul_le_mul_of_nonneg_left hN hκA
    have h4 := mul_le_mul_of_nonneg_left hCS (sq_nonneg κ)
    have hN0 : N ≤ 0 := by nlinarith
    have hv0 : v0 ^ 2 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg vt]
    have hvt : vt ^ 2 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg vt]
    refine ⟨pow_eq_zero_iff two_ne_zero |>.1 hv0, pow_eq_zero_iff two_ne_zero |>.1 hvt, ?_⟩
    have : ‖vx‖ ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this hB)
  · simp only [kTime, le_refl, if_true] at hθ
    simp only [zero_mul, add_zero] at hp ht
    simp only [div_zero, zero_add] at hm
    have hx0 : x0 ≠ 0 := by rintro rfl; norm_num at hp
    have hv0 : v0 = 0 := by
      rcases mul_eq_zero.1 ht with h | h
      · exact absurd h hx0
      · exact h
    subst hv0
    have hvt : vt = 0 := by
      have : x0 * vt = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hx0
      · exact h
    subst hvt
    refine ⟨rfl, rfl, ?_⟩
    have : ‖vx‖ ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this hB)
  · simp only [kTime, if_neg (not_le.2 hκ)] at hθ
    subst hθ
    have hq : 0 ≤ v0 ^ 2 / κ := div_nonneg (sq_nonneg _) hκ.le
    have h1 : v0 ^ 2 / κ = 0 := by nlinarith
    have h2 : ‖vx‖ ^ 2 = 0 := by nlinarith
    rw [div_eq_zero_iff] at h1
    refine ⟨?_, rfl, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
    rcases h1 with h | h
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · exact absurd h hκ.ne'

/-! ### The group `G_κ` -/

theorem kTime_neg (κ : ℝ) (p v : KAmb d) : kTime κ p (-v) = -kTime κ p v := by
  unfold kTime; split_ifs <;> simp only [Prod.fst_neg, Prod.snd_neg]; ring

theorem kTime_zero (κ : ℝ) (p : KAmb d) : kTime κ p 0 = 0 := by
  unfold kTime; split_ifs <;> simp

theorem kMetric_neg (κ : ℝ) (v : KAmb d) : kMetric κ (-v) = kMetric κ v := by
  simp [kMetric]

theorem kPolar_neg_right (κ : ℝ) (p v : KAmb d) : kPolar κ p (-v) = -kPolar κ p v := by
  simp only [kPolar, Causal.Flat.minkB, Prod.fst_neg, Prod.snd_neg, inner_neg_right]; ring

/-- A linear map preserving `F_κ` preserves its polar form. -/
theorem kPolar_map {κ : ℝ} {g : KAmb d →ₗ[ℝ] KAmb d} (hg : ∀ p, kForm κ (g p) = kForm κ p)
    (p q : KAmb d) : kPolar κ (g p) (g q) = kPolar κ p q := by
  rw [kPolar_eq, kPolar_eq, ← map_add, hg, hg, hg]

/-- **The group `G_κ`** of the κ-model: linear automorphisms of `ℝ × ℝ^{1,d}` preserving `F_κ`,
the metric of `X_κ`, the determinant `1` and the time orientation. At `κ = −1` it stands for
`Isom₀(AdS)` (that it is the identity component is not proved: SCOPE (a)); at `κ = 0` it
contains `Isom(E^{1,d})` (`GX.kOfIsom`). -/
def kGroup (κ : ℝ) (d : ℕ) : Subgroup (KAmb d ≃ₗ[ℝ] KAmb d) where
  carrier := {g | (∀ p, kForm κ (g p) = kForm κ p) ∧
    (∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 → kMetric κ (g v) = kMetric κ v) ∧
    LinearMap.det (g : KAmb d →ₗ[ℝ] KAmb d) = 1 ∧
    (∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 → IsKFuture κ p v → IsKFuture κ (g p) (g v))}
  one_mem' := ⟨fun _ => rfl, fun _ _ _ _ => rfl, by simp, fun _ _ _ _ h => h⟩
  mul_mem' := by
    rintro g h ⟨hg, hg', hg'', hg'''⟩ ⟨hh, hh', hh'', hh'''⟩
    have hpol := kPolar_map (g := (h : KAmb d →ₗ[ℝ] KAmb d)) hh
    have hp' : ∀ p ∈ kModel κ d, h p ∈ kModel κ d := fun p hp => by
      show kForm κ (h p) = 1; rw [hh]; exact hp
    have hv' : ∀ p v, kPolar κ p v = 0 → kPolar κ (h p) (h v) = 0 := fun p v hv => by
      have := hpol p v; simp only [LinearEquiv.coe_coe] at this; rw [this]; exact hv
    refine ⟨fun p => ?_, fun p hp v hv => ?_, ?_, fun p hp v hv hf => ?_⟩
    · show kForm κ (g (h p)) = _; rw [hg, hh]
    · show kMetric κ (g (h v)) = _
      rw [hg' _ (hp' p hp) _ (hv' p v hv), hh' p hp v hv]
    · show LinearMap.det ((g : KAmb d →ₗ[ℝ] KAmb d) ∘ₗ (h : KAmb d →ₗ[ℝ] KAmb d)) = 1
      rw [LinearMap.det_comp, hg'', hh'', one_mul]
    · exact hg''' _ (hp' p hp) _ (hv' p v hv) (hh''' p hp v hv hf)
  inv_mem' := by
    rintro g ⟨hg, hg', hg'', hg'''⟩
    have hF : ∀ p, kForm κ (g.symm p) = kForm κ p := fun p => by
      rw [← hg (g.symm p), LinearEquiv.apply_symm_apply]
    have hpol := kPolar_map (g := (g.symm : KAmb d →ₗ[ℝ] KAmb d)) hF
    have hX : ∀ p ∈ kModel κ d, g.symm p ∈ kModel κ d := fun p hp => by
      show kForm κ (g.symm p) = 1; rw [hF]; exact hp
    have hT : ∀ p v, kPolar κ p v = 0 → kPolar κ (g.symm p) (g.symm v) = 0 := fun p v hv => by
      have := hpol p v; simp only [LinearEquiv.coe_coe] at this; rw [this]; exact hv
    have hM : ∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 →
        kMetric κ (g.symm v) = kMetric κ v := fun p hp v hv => by
      have := hg' _ (hX p hp) _ (hT p v hv)
      rw [LinearEquiv.apply_symm_apply] at this; exact this.symm
    refine ⟨hF, hM, ?_, fun p hp v hv hf => ?_⟩
    · show LinearMap.det (g.symm : KAmb d →ₗ[ℝ] KAmb d) = 1
      have h1 := LinearMap.det_comp (g.symm : KAmb d →ₗ[ℝ] KAmb d) (g : KAmb d →ₗ[ℝ] KAmb d)
      rw [show (g.symm : KAmb d →ₗ[ℝ] KAmb d) ∘ₗ (g : KAmb d →ₗ[ℝ] KAmb d) = LinearMap.id from
        LinearMap.ext fun x => by simp, LinearMap.det_id, hg'', mul_one] at h1
      exact h1.symm
    · show IsKFuture κ (g.symm p) (g.symm v)
      refine ⟨by rw [hM p hp v hv]; exact hf.1, ?_⟩
      by_contra hneg'
      have hneg := not_le.1 hneg'
      have hfut : IsKFuture κ (g.symm p) (-(g.symm v)) :=
        ⟨by rw [kMetric_neg, hM p hp v hv]; exact hf.1, by rw [kTime_neg]; linarith⟩
      have hT' : kPolar κ (g.symm p) (-(g.symm v)) = 0 := by
        rw [kPolar_neg_right, hT p v hv, neg_zero]
      have h2 := hg''' _ (hX p hp) _ hT' hfut
      rw [map_neg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h2
      have h2' := h2.2
      rw [kTime_neg] at h2'
      have h0 : kTime κ p v = 0 := le_antisymm (by linarith) hf.2
      have := eq_zero_of_kTime_eq_zero hp hv hf.1 h0
      rw [this, map_zero, kTime_zero] at hneg
      exact lt_irrefl _ hneg

theorem mem_kGroup_iff {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} : g ∈ kGroup κ d ↔
    (∀ p, kForm κ (g p) = kForm κ p) ∧
    (∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 → kMetric κ (g v) = kMetric κ v) ∧
    LinearMap.det (g : KAmb d →ₗ[ℝ] KAmb d) = 1 ∧
    (∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 → IsKFuture κ p v → IsKFuture κ (g p) (g v)) :=
  Iff.rfl

/-- `G_κ` preserves `X_κ`. -/
theorem kGroup_mem_kModel {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} (hg : g ∈ kGroup κ d) {p : KAmb d}
    (hp : p ∈ kModel κ d) : g p ∈ kModel κ d := by
  show kForm κ (g p) = 1; rw [hg.1]; exact hp

/-! ### The stabiliser of `p₀` is `SO₀(1,d)`, acting on `T_{p₀}X_κ = ℝ^{1,d}` -/

theorem minkQ_smul_sub_smul (a b : ℝ) (x y : Causal.Minkowski d) :
    Causal.Flat.minkQ (a • x - b • y) = a ^ 2 * Causal.Flat.minkQ x -
      2 * a * b * Causal.Flat.minkB x y + b ^ 2 * Causal.Flat.minkQ y := by
  simp only [Causal.Flat.minkQ, Causal.Flat.minkB, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, norm_sub_sq_real, norm_smul, inner_smul_left, inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs, RCLike.conj_to_real]
  ring

@[simp] theorem kPolar_kBase (κ : ℝ) (q : KAmb d) : kPolar κ (kBase d) q = q.1 := by
  simp [kPolar, kBase, Causal.Flat.minkB]

@[simp] theorem kTime_kBase (κ : ℝ) (v : KAmb d) : kTime κ (kBase d) v = v.2.1 := by
  unfold kTime; split_ifs <;> simp [kBase]

/-- `A ↦ diag(1, A)`. -/
def kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) : KAmb d ≃ₗ[ℝ] KAmb d :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) A

@[simp] theorem kLin_apply (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (p : KAmb d) :
    kLin A p = (p.1, A p.2) := rfl

theorem det_kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) :
    LinearMap.det (kLin A : KAmb d →ₗ[ℝ] KAmb d) =
      LinearMap.det (A : Causal.Minkowski d →ₗ[ℝ] Causal.Minkowski d) := by
  have : (kLin A : KAmb d →ₗ[ℝ] KAmb d) =
      LinearMap.prodMap LinearMap.id (A : Causal.Minkowski d →ₗ[ℝ] Causal.Minkowski d) :=
    LinearMap.ext fun p => rfl
  rw [this, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- For a causal tangent vector `v` at `p ∈ X_κ` (`κ ≤ 0`), the vector `x₀ v_w − v₀ w` of
`ℝ^{1,d}` is causal; its time component is `kTime κ p v`. -/
theorem minkQ_kTimeVec_nonpos {κ : ℝ} (hκ : κ ≤ 0) {p v : KAmb d} (hp : p ∈ kModel κ d)
    (ht : kPolar κ p v = 0) (hm : kMetric κ v ≤ 0) :
    Causal.Flat.minkQ (p.1 • v.2 - v.1 • p.2) ≤ 0 := by
  simp only [kModel, kForm, mem_setOf_eq] at hp
  simp only [kPolar] at ht
  simp only [kMetric] at hm
  rw [minkQ_smul_sub_smul, Causal.Flat.minkB_comm]
  rcases hκ.lt_or_eq with hκ | rfl
  · have hm' : 0 ≤ v.1 ^ 2 + κ * Causal.Flat.minkQ v.2 := by
      have h1 := mul_le_mul_of_nonpos_left hm hκ.le
      rw [mul_zero, mul_add, mul_div_cancel₀ _ hκ.ne] at h1
      exact h1
    have key : κ * (p.1 ^ 2 * Causal.Flat.minkQ v.2 -
        2 * p.1 * v.1 * Causal.Flat.minkB p.2 v.2 + v.1 ^ 2 * Causal.Flat.minkQ p.2) =
        p.1 ^ 2 * (v.1 ^ 2 + κ * Causal.Flat.minkQ v.2) + v.1 ^ 2 := by
      linear_combination (-2 * p.1 * v.1) * ht + v.1 ^ 2 * hp
    have h2 : 0 ≤ κ * (p.1 ^ 2 * Causal.Flat.minkQ v.2 -
        2 * p.1 * v.1 * Causal.Flat.minkB p.2 v.2 + v.1 ^ 2 * Causal.Flat.minkQ p.2) := by
      rw [key]; positivity
    nlinarith
  · simp only [zero_mul, add_zero] at hp ht
    simp only [div_zero, zero_add] at hm
    have hv0 : v.1 = 0 := by
      rcases mul_eq_zero.1 ht with h | h
      · rw [h] at hp; norm_num at hp
      · exact h
    rw [hv0, hp]; simpa using hm

theorem kLin_mem_kGroup (κ : ℝ) {A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d}
    (hA : A ∈ Causal.Flat.lorentz d) : kLin A ∈ kGroup κ d := by
  refine ⟨fun p => ?_, fun p _ v _ => ?_, ?_, fun p hp v hv hf => ?_⟩
  · simp [kForm, Causal.Flat.lorentz.minkQ_apply hA]
  · simp [kMetric, Causal.Flat.lorentz.minkQ_apply hA]
  · rw [det_kLin]; exact Causal.Flat.lorentz.det_eq_one hA
  · refine ⟨by simpa [kMetric, Causal.Flat.lorentz.minkQ_apply hA] using hf.1, ?_⟩
    have h2 := hf.2
    simp only [kTime] at h2 ⊢
    split_ifs with hκ
    · rw [if_pos hκ] at h2
      have hu : Causal.Flat.IsFutureCausal (p.1 • v.2 - v.1 • p.2) :=
        ⟨by simpa [mul_comm] using h2, minkQ_kTimeVec_nonpos hκ hp hv hf.1⟩
      have := (Causal.Flat.lorentz.isFutureCausal_apply hA hu).1
      simpa [map_sub, map_smul, mul_comm] using this
    · rw [if_neg hκ] at h2
      have hκ' : 0 < κ := lt_of_not_ge hκ
      have hq : Causal.Flat.minkQ v.2 ≤ 0 := by
        have := div_nonneg (sq_nonneg v.1) hκ'.le
        have := hf.1; simp only [kMetric] at this; linarith
      exact (Causal.Flat.lorentz.isFutureCausal_apply hA ⟨h2, hq⟩).1

/-- `A ↦ diag(1, A)` as a group homomorphism. -/
def kLinHom (d : ℕ) : (Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) →* (KAmb d ≃ₗ[ℝ] KAmb d) where
  toFun := kLin
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem kLinHom_injective : Function.Injective (kLinHom d) := by
  intro A B h
  refine LinearEquiv.ext fun u => ?_
  have := congrArg (fun g : KAmb d ≃ₗ[ℝ] KAmb d => (g (0, u)).2) h
  simpa [kLinHom] using this

/-- **The stabiliser of `p₀` in `G_κ`.** -/
def kStab (κ : ℝ) (d : ℕ) : Subgroup (KAmb d ≃ₗ[ℝ] KAmb d) :=
  kGroup κ d ⊓ MulAction.stabilizer (KAmb d ≃ₗ[ℝ] KAmb d) (kBase d)

theorem mem_kStab_iff {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} :
    g ∈ kStab κ d ↔ g ∈ kGroup κ d ∧ g (kBase d) = kBase d := Iff.rfl

theorem apply_kBase_of_mem_kStab {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} (hg : g ∈ kStab κ d) :
    g (kBase d) = kBase d := hg.2

/-- An element of `G_κ` fixing `p₀` has no `x₀`-component on `{0} × ℝ^{1,d}`. -/
theorem fst_apply_inr_of_mem_kStab {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} (hg : g ∈ kStab κ d)
    (u : Causal.Minkowski d) : (g (0, u)).1 = 0 := by
  have := kPolar_map (g := (g : KAmb d →ₗ[ℝ] KAmb d)) hg.1.1 (kBase d) (0, u)
  simp only [LinearEquiv.coe_coe, apply_kBase_of_mem_kStab hg, kPolar_kBase] at this
  exact this

/-- **Every element of `G_κ` fixing `p₀` is `diag(1, A)` with `A ∈ SO₀(1,d)`** (l.647–648:
« `SO₀(1,2)` can be considered as the group of isometries of AdS₃ fixing `p` »). -/
theorem exists_kLin_of_mem_kStab {κ : ℝ} {g : KAmb d ≃ₗ[ℝ] KAmb d} (hg : g ∈ kStab κ d) :
    ∃ A ∈ Causal.Flat.lorentz d, g = kLin A := by
  have hg' : g⁻¹ ∈ kStab κ d := (kStab κ d).inv_mem hg
  have h0 := fst_apply_inr_of_mem_kStab hg
  have h0' := fst_apply_inr_of_mem_kStab hg'
  have e1 : ∀ u, g (0, u) = (0, (g (0, u)).2) := fun u => Prod.ext (h0 u) rfl
  have e2 : ∀ u, g.symm (0, u) = (0, (g.symm (0, u)).2) := fun u => Prod.ext (h0' u) rfl
  let A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d :=
    { toFun := fun u => (g (0, u)).2
      map_add' := fun u v => by
        rw [show ((0 : ℝ), u + v) = (0, u) + (0, v) by simp, map_add]; rfl
      map_smul' := fun c u => by
        rw [show ((0 : ℝ), c • u) = c • ((0 : ℝ), u) by simp, map_smul]; rfl
      invFun := fun u => (g.symm (0, u)).2
      left_inv := fun u => by
        show (g.symm (0, (g (0, u)).2)).2 = u
        rw [← e1, LinearEquiv.symm_apply_apply]
      right_inv := fun u => by
        show (g (0, (g.symm (0, u)).2)).2 = u
        rw [← e2, LinearEquiv.apply_symm_apply] }
  have hgA : g = kLin A := by
    ext1 p
    have hp : p = p.1 • kBase d + ((0 : ℝ), p.2) := by
      ext <;> simp [kBase]
    rw [hp, map_add, map_smul, apply_kBase_of_mem_kStab hg, kLin_apply]
    simp only [kBase, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.fst_add,
      Prod.snd_add, zero_add, add_zero]
    rw [e1 p.2, Prod.mk_add_mk, add_zero, zero_add]; rfl
  refine ⟨A, ⟨fun u => ?_, fun u hu => ?_, ?_⟩, hgA⟩
  · have := hg.1.2.1 (kBase d) (kBase_mem κ) (0, u) (by simp)
    rw [e1] at this
    simp only [kMetric] at this
    simp at this
    exact this
  · have hf : IsKFuture κ (kBase d) (0, u) :=
      ⟨by simpa [kMetric] using hu.2, by simpa using hu.1⟩
    have := hg.1.2.2.2 (kBase d) (kBase_mem κ) (0, u) (by simp) hf
    rw [apply_kBase_of_mem_kStab hg, e1] at this
    have h1 := this.1
    have h2 := this.2
    simp only [kMetric, kTime_kBase] at h1 h2
    simp at h1
    exact ⟨h2, h1⟩
  · have := hg.1.2.2.1
    rw [hgA, det_kLin] at this
    exact this

/-- **The stabiliser of `p₀` is the image of `SO₀(1,d)`.** -/
theorem kStab_eq_map (κ : ℝ) : kStab κ d = (Causal.Flat.lorentz d).map (kLinHom d) := by
  ext g
  constructor
  · intro hg
    obtain ⟨A, hA, rfl⟩ := exists_kLin_of_mem_kStab hg
    exact ⟨A, hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨kLin_mem_kGroup κ hA, by simp [kLinHom, kBase, LinearEquiv.smul_def]⟩

/-- **`SO₀(1,d) ≃* Stab_{G_κ}(p₀)`**, `A ↦ diag(1, A)`. -/
def kLorentz (κ : ℝ) (d : ℕ) : Causal.Flat.lorentz d ≃* kStab κ d :=
  ((Causal.Flat.lorentz d).equivMapOfInjective (kLinHom d) kLinHom_injective).trans
    (MulEquiv.subgroupCongr (kStab_eq_map κ).symm)

@[simp] theorem coe_kLorentz_apply (κ : ℝ) (A : Causal.Flat.lorentz d) :
    ((kLorentz κ d A : kStab κ d) : KAmb d ≃ₗ[ℝ] KAmb d) = kLin (A : _ ≃ₗ[ℝ] _) := rfl

/-- **The tangent space `T_{p₀}X_κ`** `= {v : B_κ(p₀, v) = 0} = {0} × ℝ^{1,d}`. -/
def kTangent (κ : ℝ) (d : ℕ) : Submodule ℝ (KAmb d) where
  carrier := {v | kPolar κ (kBase d) v = 0}
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  smul_mem' := by intro c a ha; simp_all

/-- **`T_{p₀}X_κ ≃ ℝ^{1,d}`**, `v ↦ v_w`. -/
def kTangentEquiv (κ : ℝ) (d : ℕ) : kTangent κ d ≃ₗ[ℝ] Causal.Minkowski d where
  toFun v := (v : KAmb d).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨(0, u), by simp [kTangent]⟩
  left_inv v := by
    have h : (v : KAmb d).1 = 0 := by simpa [kTangent] using v.2
    exact Subtype.ext (Prod.ext h.symm rfl)
  right_inv _ := rfl

/-- `T_{p₀}X_κ ≃ ℝ^{1,d}` is an isometry: the metric of `X_κ` at `p₀` is `Q`. -/
theorem kMetric_kTangentEquiv_symm (κ : ℝ) (u : Causal.Minkowski d) :
    kMetric κ ((kTangentEquiv κ d).symm u : KAmb d) = Causal.Flat.minkQ u := by
  simp [kTangentEquiv, kMetric]

/-- **The link of `p₀`**: `S(T_{p₀}X_κ) ≃ₜ S(ℝ^{1,d}) = HSᵈ`, along `kTangentEquiv`. -/
def kLink (κ : ℝ) (d : ℕ) : RaySphere (kTangent κ d) ≃ₜ HS d :=
  raySphereHomeomorph (kTangentEquiv κ d)

/-- `diag(1, A)` preserves `T_{p₀}X_κ`. -/
theorem kLin_mem_kTangent (κ : ℝ) (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d)
    (v : kTangent κ d) : kLin A (v : KAmb d) ∈ kTangent κ d := by
  have h : (v : KAmb d).1 = 0 := by simpa [kTangent] using v.2
  simp [kTangent, h]

/-- **The stabiliser acts on `T_{p₀}X_κ ≃ ℝ^{1,d}` as `SO₀(1,d)`**, so the link
`S(T_{p₀}X_κ)` of `p₀` is `HSᵈ = GX.HS d` under `GX.hsAction`. -/
theorem kTangentEquiv_kLin (κ : ℝ) (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d)
    (v : kTangent κ d) :
    kTangentEquiv κ d ⟨kLin A (v : KAmb d), kLin_mem_kTangent κ A v⟩ = A (kTangentEquiv κ d v) :=
  rfl

/-! ### The functions `c`, `s` and the exponential map `exp_κ` -/

/-- `c(z) = cos √z` for `z ≥ 0`, `cosh √(−z)` for `z < 0`: the even entire function
`Σ (−z)ⁿ/(2n)!`, so that `c(κQ(w))` is the `x₀`-coordinate of `exp_κ(w)`. -/
def kC (z : ℝ) : ℝ := if 0 ≤ z then Real.cos (√z) else Real.cosh (√(-z))

/-- `s(z) = sin √z / √z` for `z > 0`, `sinh √(−z) / √(−z)` for `z < 0`, `1` at `0`: the entire
function `Σ (−z)ⁿ/(2n+1)!`. -/
def kS (z : ℝ) : ℝ :=
  if 0 < z then Real.sin (√z) / √z else if z < 0 then Real.sinh (√(-z)) / √(-z) else 1

@[simp] theorem kC_zero : kC 0 = 1 := by simp [kC]

@[simp] theorem kS_zero : kS 0 = 1 := by simp [kS]

theorem kC_sq_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : kC (θ ^ 2) = Real.cos θ := by
  rw [kC, if_pos (sq_nonneg θ), Real.sqrt_sq hθ]

theorem kS_sq_of_pos {θ : ℝ} (hθ : 0 < θ) : kS (θ ^ 2) = Real.sin θ / θ := by
  rw [kS, if_pos (by positivity), Real.sqrt_sq hθ.le]

theorem kC_neg_sq_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : kC (-θ ^ 2) = Real.cosh θ := by
  rcases hθ.lt_or_eq with hθ | rfl
  · rw [kC, if_neg (by nlinarith), neg_neg, Real.sqrt_sq hθ.le]
  · simp

theorem kS_neg_sq_of_pos {θ : ℝ} (hθ : 0 < θ) : kS (-θ ^ 2) = Real.sinh θ / θ := by
  rw [kS, if_neg (by nlinarith), if_pos (by nlinarith), neg_neg, Real.sqrt_sq hθ.le]

/-- `c(z)² + z s(z)² = 1`. -/
theorem kC_sq_add_mul_kS_sq (z : ℝ) : kC z ^ 2 + z * kS z ^ 2 = 1 := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have h := Real.sqrt_pos.2 (neg_pos.2 hz)
    have hs := Real.sq_sqrt (neg_pos.2 hz).le
    rw [kC, kS, if_neg (not_le.2 hz), if_neg (not_lt.2 hz.le), if_pos hz, div_pow, hs,
      Real.cosh_sq]
    have hz0 := hz.ne
    field_simp
    ring
  · simp
  · have h := Real.sqrt_pos.2 hz
    have hs := Real.sq_sqrt hz.le
    rw [kC, kS, if_pos hz.le, if_pos hz, div_pow, hs]
    field_simp
    rw [Real.cos_sq_add_sin_sq]

theorem sqrt_lt_pi_of_lt {z : ℝ} (hz : z < π ^ 2) : √z < π :=
  (Real.sqrt_lt' Real.pi_pos).2 hz

theorem kS_pos {z : ℝ} (hz : z < π ^ 2) : 0 < kS z := by
  unfold kS
  split_ifs with h1 h2
  · exact div_pos (Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.2 h1) (sqrt_lt_pi_of_lt hz))
      (Real.sqrt_pos.2 h1)
  · exact div_pos (Real.sinh_pos_iff.2 (Real.sqrt_pos.2 (neg_pos.2 h2)))
      (Real.sqrt_pos.2 (neg_pos.2 h2))
  · exact one_pos

theorem neg_one_lt_kC {z : ℝ} (hz : z < π ^ 2) : -1 < kC z := by
  unfold kC
  split_ifs with h
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (Real.sqrt_nonneg _) le_rfl (sqrt_lt_pi_of_lt hz)
  · linarith [Real.one_le_cosh (√(-z))]

theorem kC_injOn : InjOn kC (Iio (π ^ 2)) := by
  intro a ha b hb h
  have hle : ∀ z, 0 ≤ z → kC z ≤ 1 := fun z hz => by rw [kC, if_pos hz]; exact Real.cos_le_one _
  have hgt : ∀ z, z < 0 → 1 < kC z := fun z hz => by
    rw [kC, if_neg (not_le.2 hz)]
    exact Real.one_lt_cosh.2 (Real.sqrt_pos.2 (neg_pos.2 hz)).ne'
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · rw [kC, kC, if_pos ha0, if_pos hb0] at h
    have := Real.injOn_cos ⟨Real.sqrt_nonneg a, (sqrt_lt_pi_of_lt ha).le⟩
      ⟨Real.sqrt_nonneg b, (sqrt_lt_pi_of_lt hb).le⟩ h
    rwa [Real.sqrt_inj ha0 hb0] at this
  · linarith [hle a ha0, hgt b hb0]
  · linarith [hgt a ha0, hle b hb0]
  · rw [kC, kC, if_neg (not_le.2 ha0), if_neg (not_le.2 hb0)] at h
    have := Real.cosh_injOn (Real.sqrt_nonneg (-a)) (Real.sqrt_nonneg (-b)) h
    rw [Real.sqrt_inj (neg_pos.2 ha0).le (neg_pos.2 hb0).le] at this
    linarith

/-- **The exponential map of `X_κ` at `p₀`**: `exp_κ(w) = (c(κQ(w)), s(κQ(w)) w)`. -/
def kExp (κ : ℝ) (w : Causal.Minkowski d) : KAmb d :=
  (kC (κ * Causal.Flat.minkQ w), kS (κ * Causal.Flat.minkQ w) • w)

/-- **The domain** `{w : κQ(w) < π²}` of the exponential chart (the vectors before the first
conjugate point). -/
def kDom (κ : ℝ) (d : ℕ) : Set (Causal.Minkowski d) := {w | κ * Causal.Flat.minkQ w < π ^ 2}

/-- **`E_κ(p₀)`** `= {p ∈ X_κ : x₀ > −1}`. -/
def kE (κ : ℝ) (d : ℕ) : Set (KAmb d) := {p | p ∈ kModel κ d ∧ -1 < p.1}

theorem kExp_mem (κ : ℝ) (w : Causal.Minkowski d) : kExp κ w ∈ kModel κ d := by
  show kForm κ (kExp κ w) = 1
  simp only [kForm, kExp, Causal.Flat.minkQ_smul]
  have := kC_sq_add_mul_kS_sq (κ * Causal.Flat.minkQ w)
  linear_combination this

@[simp] theorem kExp_zero (κ : ℝ) : kExp κ (0 : Causal.Minkowski d) = kBase d := by
  simp [kExp, kBase]

theorem zero_mem_kDom (κ : ℝ) : (0 : Causal.Minkowski d) ∈ kDom κ d := by
  simp [kDom, Real.pi_pos]

/-- `exp_κ` is injective on its domain. -/
theorem kExp_injOn (κ : ℝ) : InjOn (kExp κ) (kDom κ d) := by
  intro w hw w' hw' h
  have h1 : kC (κ * Causal.Flat.minkQ w) = kC (κ * Causal.Flat.minkQ w') := congrArg Prod.fst h
  have hz := kC_injOn hw hw' h1
  have h2 : kS (κ * Causal.Flat.minkQ w) • w = kS (κ * Causal.Flat.minkQ w') • w' :=
    congrArg Prod.snd h
  rw [← hz] at h2
  exact smul_right_injective _ (kS_pos hw).ne' h2

/-- **`E_κ(p₀) = exp_κ {κQ(w) < π²}`**. -/
theorem kExp_image_kDom (κ : ℝ) : kExp κ '' kDom κ d = kE κ d := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨kExp_mem κ w, neg_one_lt_kC hw⟩
  · rintro ⟨hp, hp1⟩
    have hp' : p.1 ^ 2 + κ * Causal.Flat.minkQ p.2 = 1 := hp
    rcases lt_trichotomy p.1 1 with h1 | h1 | h1
    · -- elliptic: `x₀ = cos θ`, `0 < θ < π`
      set θ := Real.arccos p.1
      have hθ0 : 0 < θ := Real.arccos_pos.2 h1
      have hθπ : θ < π := Real.arccos_lt_pi.2 hp1
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
      have hsin2 : Real.sin θ ^ 2 = 1 - p.1 ^ 2 := by
        rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]
      have hcos : Real.cos θ = p.1 := Real.cos_arccos hp1.le h1.le
      have hz : κ * Causal.Flat.minkQ ((θ / Real.sin θ) • p.2) = θ ^ 2 := by
        rw [Causal.Flat.minkQ_smul, div_pow, hsin2]
        have : κ * Causal.Flat.minkQ p.2 = 1 - p.1 ^ 2 := by linarith
        have hne : (1 - p.1 ^ 2) ≠ 0 := by rw [← hsin2]; positivity
        field_simp
        linear_combination this
      refine ⟨(θ / Real.sin θ) • p.2, ?_, ?_⟩
      · show κ * Causal.Flat.minkQ _ < π ^ 2
        rw [hz]; exact pow_lt_pow_left₀ hθπ hθ0.le two_ne_zero
      · simp only [kExp, hz, kC_sq_of_nonneg hθ0.le, kS_sq_of_pos hθ0, hcos, smul_smul]
        rw [show Real.sin θ / θ * (θ / Real.sin θ) = 1 by field_simp, one_smul]
    · refine ⟨p.2, ?_, ?_⟩
      · show κ * Causal.Flat.minkQ _ < π ^ 2
        have : κ * Causal.Flat.minkQ p.2 = 0 := by rw [h1] at hp'; linarith
        rw [this]; positivity
      · have : κ * Causal.Flat.minkQ p.2 = 0 := by rw [h1] at hp'; linarith
        simp only [kExp, this, kC_zero, kS_zero, one_smul]
        exact Prod.ext h1.symm rfl
    · -- hyperbolic: `x₀ = cosh θ`, `θ > 0`
      set θ := Real.arcosh p.1
      have hθ0 : 0 < θ := Real.arcosh_pos h1
      have hsinh2 : Real.sinh θ ^ 2 = p.1 ^ 2 - 1 := by
        rw [Real.sinh_arcosh h1.le, Real.sq_sqrt (by nlinarith)]
      have hsinh : 0 < Real.sinh θ := Real.sinh_pos_iff.2 hθ0
      have hcosh : Real.cosh θ = p.1 := Real.cosh_arcosh h1.le
      have hz : κ * Causal.Flat.minkQ ((θ / Real.sinh θ) • p.2) = -θ ^ 2 := by
        rw [Causal.Flat.minkQ_smul, div_pow, hsinh2]
        have : κ * Causal.Flat.minkQ p.2 = 1 - p.1 ^ 2 := by linarith
        have hne : (p.1 ^ 2 - 1) ≠ 0 := by rw [← hsinh2]; positivity
        field_simp
        linear_combination this
      refine ⟨(θ / Real.sinh θ) • p.2, ?_, ?_⟩
      · show κ * Causal.Flat.minkQ _ < π ^ 2
        rw [hz]; have := Real.pi_pos; nlinarith
      · simp only [kExp, hz, kC_neg_sq_of_nonneg hθ0.le, kS_neg_sq_of_pos hθ0, hcosh, smul_smul]
        rw [show Real.sinh θ / θ * (θ / Real.sinh θ) = 1 by field_simp, one_smul]

theorem kE_subset (κ : ℝ) : kE κ d ⊆ kModel κ d := fun _ h => h.1

/-- **`exp_κ` commutes with `SO₀(1,d)`**: `exp_κ(A w) = diag(1, A) exp_κ(w)`. -/
theorem kExp_lorentz (κ : ℝ) {A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d}
    (hA : A ∈ Causal.Flat.lorentz d) (w : Causal.Minkowski d) :
    kExp κ (A w) = kLin A (kExp κ w) := by
  simp [kExp, Causal.Flat.lorentz.minkQ_apply hA]

/-! ### Radial geodesics, the Jacobi function and conjugate points -/

/-- **The normal Jacobi function** `j(s) = s · s(a s²)` along a radial geodesic with
`a = κQ(σ)`: `sin(√a s)/√a`, `sinh(√−a s)/√−a` or `s`. The normal Jacobi fields vanishing at `p₀`
are `j(s) E(s)`, `E` parallel (SCOPE (d)). -/
def kJac (a s : ℝ) : ℝ := s * kS (a * s ^ 2)

theorem kC_mul_sq_of_pos {a : ℝ} (ha : 0 < a) (s : ℝ) :
    kC (a * s ^ 2) = Real.cos (√a * s) := by
  have : a * s ^ 2 = (√a * |s|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha.le, sq_abs]
  rw [this, kC_sq_of_nonneg (by positivity)]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg hs, mul_neg, Real.cos_neg]

theorem kC_mul_sq_of_neg {a : ℝ} (ha : a < 0) (s : ℝ) :
    kC (a * s ^ 2) = Real.cosh (√(-a) * s) := by
  have : a * s ^ 2 = -(√(-a) * |s|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (neg_pos.2 ha).le, sq_abs]; ring
  rw [this, kC_neg_sq_of_nonneg (by positivity)]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg hs, mul_neg, Real.cosh_neg]

theorem kJac_of_pos {a : ℝ} (ha : 0 < a) (s : ℝ) : kJac a s = Real.sin (√a * s) / √a := by
  have hsa := Real.sqrt_pos.2 ha
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have : a * s ^ 2 = (√a * -s) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]; ring
    rw [kJac, this, kS_sq_of_pos (by nlinarith), mul_neg, Real.sin_neg]
    have hs0 := hs.ne
    field_simp
  · simp [kJac]
  · have : a * s ^ 2 = (√a * s) ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le]
    rw [kJac, this, kS_sq_of_pos (by positivity)]
    field_simp

theorem kJac_of_neg {a : ℝ} (ha : a < 0) (s : ℝ) :
    kJac a s = Real.sinh (√(-a) * s) / √(-a) := by
  have hsa := Real.sqrt_pos.2 (neg_pos.2 ha)
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have : a * s ^ 2 = -(√(-a) * -s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (neg_pos.2 ha).le]; ring
    rw [kJac, this, kS_neg_sq_of_pos (by nlinarith), mul_neg, Real.sinh_neg]
    have hs0 := hs.ne
    field_simp
  · simp [kJac]
  · have : a * s ^ 2 = -(√(-a) * s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (neg_pos.2 ha).le]; ring
    rw [kJac, this, kS_neg_sq_of_pos (by positivity)]
    field_simp

@[simp] theorem kJac_zero_left (s : ℝ) : kJac 0 s = s := by simp [kJac]

@[simp] theorem kJac_zero_right (a : ℝ) : kJac a 0 = 0 := by simp [kJac]

/-- `j' = c(a s²)`. -/
theorem hasDerivAt_kJac (a s : ℝ) : HasDerivAt (kJac a) (kC (a * s ^ 2)) s := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hsa := Real.sqrt_pos.2 (neg_pos.2 ha)
    have hf : kJac a = fun s => Real.sinh (√(-a) * s) / √(-a) := funext (kJac_of_neg ha)
    rw [hf, kC_mul_sq_of_neg ha]
    have := (((hasDerivAt_id s).const_mul (√(-a))).sinh).div_const (√(-a))
    refine this.congr_deriv ?_
    simp only [id, mul_one]
    field_simp
  · have hf : kJac 0 = id := funext kJac_zero_left
    rw [hf]; simpa using hasDerivAt_id s
  · have hsa := Real.sqrt_pos.2 ha
    have hf : kJac a = fun s => Real.sin (√a * s) / √a := funext (kJac_of_pos ha)
    rw [hf, kC_mul_sq_of_pos ha]
    have := (((hasDerivAt_id s).const_mul (√a)).sin).div_const (√a)
    refine this.congr_deriv ?_
    simp only [id, mul_one]
    field_simp

/-- `(c(a s²))' = −a j(s)`: so `j'' = −a j`, the Jacobi equation in constant curvature. -/
theorem hasDerivAt_kC_mul_sq (a s : ℝ) :
    HasDerivAt (fun s => kC (a * s ^ 2)) (-a * kJac a s) s := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hsa := Real.sqrt_pos.2 (neg_pos.2 ha)
    have hf : (fun s => kC (a * s ^ 2)) = fun s => Real.cosh (√(-a) * s) :=
      funext (kC_mul_sq_of_neg ha)
    rw [hf, kJac_of_neg ha]
    have := ((hasDerivAt_id s).const_mul (√(-a))).cosh
    refine this.congr_deriv ?_
    have h2 := Real.sq_sqrt (neg_pos.2 ha).le
    simp only [id, mul_one]
    field_simp
    rw [h2]; ring
  · simpa using hasDerivAt_const s (1 : ℝ)
  · have hsa := Real.sqrt_pos.2 ha
    have hf : (fun s => kC (a * s ^ 2)) = fun s => Real.cos (√a * s) :=
      funext (kC_mul_sq_of_pos ha)
    rw [hf, kJac_of_pos ha]
    have := ((hasDerivAt_id s).const_mul (√a)).cos
    refine this.congr_deriv ?_
    have h2 := Real.sq_sqrt ha.le
    simp only [id, mul_one]
    field_simp
    rw [h2]; ring

/-- **The radial curve** `s ↦ exp_κ(s σ) = (c(a s²), j(s) σ)`, `a = κQ(σ)`. -/
theorem kExp_smul (κ : ℝ) (σ : Causal.Minkowski d) (s : ℝ) :
    kExp κ (s • σ) = (kC (κ * Causal.Flat.minkQ σ * s ^ 2),
      kJac (κ * Causal.Flat.minkQ σ) s • σ) := by
  simp only [kExp, kJac, Causal.Flat.minkQ_smul, smul_smul]
  rw [show κ * (s ^ 2 * Causal.Flat.minkQ σ) = κ * Causal.Flat.minkQ σ * s ^ 2 by ring]
  rw [mul_comm (kS _) s]

/-- **The radial curves are geodesics of `X_κ`**: `γ(s) = exp_κ(s σ)` solves
`γ'' = −κQ(σ) γ`, the geodesic equation of the quadric `{F_κ = 1}` (`F_κ(γ') = κQ(σ)`), with
`γ(0) = p₀` and `γ'(0) = (0, σ)`. -/
theorem kGeodesic_hasDerivAt (κ : ℝ) (σ : Causal.Minkowski d) (s : ℝ) :
    HasDerivAt (fun s => kExp κ (s • σ))
        ((-(κ * Causal.Flat.minkQ σ) * kJac (κ * Causal.Flat.minkQ σ) s,
          kC (κ * Causal.Flat.minkQ σ * s ^ 2) • σ) : KAmb d) s ∧
      HasDerivAt (fun s => ((-(κ * Causal.Flat.minkQ σ) * kJac (κ * Causal.Flat.minkQ σ) s,
          kC (κ * Causal.Flat.minkQ σ * s ^ 2) • σ) : KAmb d))
        (-(κ * Causal.Flat.minkQ σ) • kExp κ (s • σ)) s := by
  set a := κ * Causal.Flat.minkQ σ
  have hγ : (fun s => kExp κ (s • σ)) = fun s => ((kC (a * s ^ 2), kJac a s • σ) : KAmb d) :=
    funext (kExp_smul κ σ)
  refine ⟨?_, ?_⟩
  · rw [hγ]
    exact (hasDerivAt_kC_mul_sq a s).prodMk ((hasDerivAt_kJac a s).smul_const σ)
  · rw [kExp_smul]
    have h1 := ((hasDerivAt_kJac a s).const_mul (-a))
    have h2 := (hasDerivAt_kC_mul_sq a s).smul_const σ
    convert h1.prodMk h2 using 1
    simp only [Prod.smul_mk, smul_eq_mul, smul_smul, a]

theorem kGeodesic_zero (κ : ℝ) (σ : Causal.Minkowski d) :
    kExp κ ((0 : ℝ) • σ) = kBase d := by simp

theorem kGeodesic_deriv_zero (κ : ℝ) (σ : Causal.Minkowski d) :
    ((-(κ * Causal.Flat.minkQ σ) * kJac (κ * Causal.Flat.minkQ σ) 0,
      kC (κ * Causal.Flat.minkQ σ * 0 ^ 2) • σ) : KAmb d) = (0, σ) := by simp

/-- **Conjugate parameters** along the radial geodesic with `a = κQ(σ)`: the zeros `s > 0` of
the normal Jacobi function. -/
def IsKConjugate (a s : ℝ) : Prop := 0 < s ∧ kJac a s = 0

theorem kJac_pos_of_nonpos {a s : ℝ} (ha : a ≤ 0) (hs : 0 < s) : 0 < kJac a s := by
  rcases ha.lt_or_eq with ha | rfl
  · rw [kJac_of_neg ha]
    have hsa := Real.sqrt_pos.2 (neg_pos.2 ha)
    exact div_pos (Real.sinh_pos_iff.2 (mul_pos hsa hs)) hsa
  · simpa using hs

theorem not_isKConjugate_of_nonpos {a s : ℝ} (ha : a ≤ 0) : ¬ IsKConjugate a s :=
  fun h => (kJac_pos_of_nonpos ha h.1).ne' h.2

/-- For `a > 0` the conjugate parameters are `n π / √a`, `n ≥ 1`. -/
theorem isKConjugate_iff_of_pos {a s : ℝ} (ha : 0 < a) :
    IsKConjugate a s ↔ ∃ n : ℕ, 0 < n ∧ s = n * π / √a := by
  have hsa := Real.sqrt_pos.2 ha
  rw [IsKConjugate, kJac_of_pos ha, div_eq_zero_iff, or_iff_left hsa.ne', Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨hs, n, hn⟩
    have hn0 : (0 : ℝ) < n := by
      have : (0 : ℝ) < n * π := by rw [hn]; positivity
      exact pos_of_mul_pos_left this Real.pi_pos.le
    have hn0' : 0 < n := by exact_mod_cast hn0
    refine ⟨n.toNat, by omega, ?_⟩
    have : ((n.toNat : ℤ) : ℝ) = n := by
      exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hn0.le)
    rw [show ((n.toNat : ℕ) : ℝ) = ((n.toNat : ℤ) : ℝ) by norm_cast, this, hn]
    field_simp
  · rintro ⟨n, hn, rfl⟩
    refine ⟨by positivity, n, ?_⟩
    push_cast
    field_simp

/-- **No conjugate point before the domain's edge**: for `s ≥ 0`, `s σ ∈ kDom` iff no conjugate
parameter lies in `]0, s]`. -/
theorem smul_mem_kDom_iff {κ : ℝ} {σ : Causal.Minkowski d} {s : ℝ} (hs : 0 ≤ s) :
    s • σ ∈ kDom κ d ↔ ∀ s' ∈ Ioc 0 s, ¬ IsKConjugate (κ * Causal.Flat.minkQ σ) s' := by
  set a := κ * Causal.Flat.minkQ σ
  have hz : κ * Causal.Flat.minkQ (s • σ) = a * s ^ 2 := by
    rw [Causal.Flat.minkQ_smul]; ring
  show κ * Causal.Flat.minkQ (s • σ) < π ^ 2 ↔ _
  rw [hz]
  rcases le_or_gt a 0 with ha | ha
  · refine iff_of_true ?_ fun s' _ => not_isKConjugate_of_nonpos ha
    have := Real.pi_pos; nlinarith [sq_nonneg s]
  · have hsa := Real.sqrt_pos.2 ha
    have key : a * s ^ 2 < π ^ 2 ↔ √a * s < π := by
      rw [show a * s ^ 2 = (√a * s) ^ 2 by rw [mul_pow, Real.sq_sqrt ha.le]]
      exact pow_lt_pow_iff_left₀ (by positivity) Real.pi_pos.le two_ne_zero
    rw [key]
    constructor
    · rintro h s' ⟨hs'0, hs's⟩ ⟨_, hj⟩
      rw [kJac_of_pos ha] at hj
      have : 0 < Real.sin (√a * s') :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hsa hs'0)
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs's hsa.le) h)
      exact (div_pos this hsa).ne' hj
    · intro h
      by_contra hc
      have hc := not_lt.1 hc
      refine h (π / √a) ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩
      · rw [div_le_iff₀ hsa]; linarith
      · rw [kJac_of_pos ha, mul_div_cancel₀ _ hsa.ne', Real.sin_pi, zero_div]

/-! ### The rays `e(v)`, the sets `e(U)` and `e(HSᵈ) = E_κ(p₀)` (l.629–638) -/

theorem smul_mem_kDom_iff_of_pos {κ : ℝ} {σ : Causal.Minkowski d} {s : ℝ} (hs : 0 ≤ s)
    (ha : 0 < κ * Causal.Flat.minkQ σ) :
    s • σ ∈ kDom κ d ↔ s < π / √(κ * Causal.Flat.minkQ σ) := by
  set a := κ * Causal.Flat.minkQ σ
  have hsa := Real.sqrt_pos.2 ha
  show κ * Causal.Flat.minkQ (s • σ) < π ^ 2 ↔ _
  rw [Causal.Flat.minkQ_smul, show κ * (s ^ 2 * Causal.Flat.minkQ σ) = (√a * s) ^ 2 by
    rw [mul_pow, Real.sq_sqrt ha.le]; ring, pow_lt_pow_iff_left₀ (by positivity) Real.pi_pos.le
    two_ne_zero, lt_div_iff₀ hsa, mul_comm]

theorem smul_mem_kDom_of_nonpos {κ : ℝ} {σ : Causal.Minkowski d} (s : ℝ)
    (ha : κ * Causal.Flat.minkQ σ ≤ 0) : s • σ ∈ kDom κ d := by
  show κ * Causal.Flat.minkQ (s • σ) < π ^ 2
  rw [Causal.Flat.minkQ_smul, show κ * (s ^ 2 * Causal.Flat.minkQ σ) =
    s ^ 2 * (κ * Causal.Flat.minkQ σ) by ring]
  have := Real.pi_pos
  nlinarith [sq_nonneg s]

/-- **The ray `e(v)`** of `v = σ ∈ HSᵈ`: the radial geodesic `s ↦ exp_κ(s σ)`, `s ≥ 0`, inside
the exponential domain. -/
def kRay (κ : ℝ) (σ : HS d) : Set (KAmb d) :=
  (fun s : ℝ => kExp κ (s • (σ : Causal.Minkowski d))) ''
    {s | 0 ≤ s ∧ s • (σ : Causal.Minkowski d) ∈ kDom κ d}

/-- **`e(v)` is the radial geodesic up to its first conjugate point, excluded**, and the whole
ray when there is none (l.629–632, uniformly in `κ`). -/
theorem kRay_eq_beforeConjugate (κ : ℝ) (σ : HS d) :
    kRay κ σ = (fun s : ℝ => kExp κ (s • (σ : Causal.Minkowski d))) ''
      {s | 0 ≤ s ∧ ∀ s' ∈ Ioc 0 s,
        ¬ IsKConjugate (κ * Causal.Flat.minkQ (σ : Causal.Minkowski d)) s'} := by
  unfold kRay
  congr 1
  ext s
  exact and_congr_right fun hs => smul_mem_kDom_iff hs

/-- With no conjugate point (`κQ(σ) ≤ 0`), `e(σ)` is the whole ray. -/
theorem kRay_of_nonpos {κ : ℝ} {σ : HS d}
    (ha : κ * Causal.Flat.minkQ (σ : Causal.Minkowski d) ≤ 0) :
    kRay κ σ = (fun s : ℝ => kExp κ (s • (σ : Causal.Minkowski d))) '' Ici 0 := by
  unfold kRay
  congr 1
  ext s
  exact and_iff_left (smul_mem_kDom_of_nonpos s ha)

/-- With `κQ(σ) > 0`, `e(σ)` is the segment `[0, π/√(κQ(σ))[` of the radial geodesic, the
first conjugate parameter being `π/√(κQ(σ))`. -/
theorem kRay_of_pos {κ : ℝ} {σ : HS d}
    (ha : 0 < κ * Causal.Flat.minkQ (σ : Causal.Minkowski d)) :
    kRay κ σ = (fun s : ℝ => kExp κ (s • (σ : Causal.Minkowski d))) ''
      Ico 0 (π / √(κ * Causal.Flat.minkQ (σ : Causal.Minkowski d))) := by
  unfold kRay
  congr 1
  ext s
  exact and_congr_right fun hs => smul_mem_kDom_iff_of_pos hs ha

theorem kRay_subset_kE (κ : ℝ) (σ : HS d) : kRay κ σ ⊆ kE κ d := by
  rintro _ ⟨s, ⟨_, hs⟩, rfl⟩
  rw [← kExp_image_kDom]
  exact ⟨_, hs, rfl⟩

theorem kBase_mem_kRay (κ : ℝ) (σ : HS d) : kBase d ∈ kRay κ σ :=
  ⟨0, ⟨le_rfl, by rw [zero_smul]; exact zero_mem_kDom κ⟩, by simp⟩

/-- **The set `e(U)`** `= ⋃_{v ∈ U} e(v)` (l.633). -/
def kSusp (κ : ℝ) (U : Set (HS d)) : Set (KAmb d) := ⋃ σ ∈ U, kRay κ σ

/-- **`e(HSᵈ) = E_κ(p₀)`** (l.637–638). -/
theorem kSusp_univ (κ : ℝ) : kSusp κ (univ : Set (HS d)) = kE κ d := by
  apply Subset.antisymm
  · exact iUnion₂_subset fun σ _ => kRay_subset_kE κ σ
  · rw [← kExp_image_kDom]
    rintro _ ⟨w, hw, rfl⟩
    by_cases h0 : w = 0
    · subst h0
      exact mem_iUnion₂.2 ⟨HS.pole d, mem_univ _, by rw [kExp_zero]; exact kBase_mem_kRay κ _⟩
    · set σ := rayNormalize (HS.pole d) w
      have hw' : ‖w‖ • (σ : Causal.Minkowski d) = w := by
        rw [coe_rayNormalize _ h0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
      refine mem_iUnion₂.2 ⟨σ, mem_univ _, ‖w‖, ⟨norm_nonneg _, ?_⟩, ?_⟩
      · rw [hw']; exact hw
      · simp only [hw']

theorem snd_eq_zero_of_mem_kE {κ : ℝ} {q : KAmb d} (hq : q ∈ kE κ d) (h : q.2 = 0) :
    q = kBase d := by
  have h1 : q.1 ^ 2 + κ * Causal.Flat.minkQ q.2 = 1 := hq.1
  rw [h, Causal.Flat.minkQ_zero, mul_zero, add_zero] at h1
  have : q.1 = 1 := by
    have h2 := hq.2
    rcases sq_eq_one_iff.1 h1 with h | h
    · exact h
    · linarith
  exact Prod.ext this h

/-- **The points of `e(U) ∖ {p₀}`**: those of `E_κ(p₀)` off `p₀` whose direction lies in `U`. -/
theorem mem_kSusp_diff_iff {κ : ℝ} {U : Set (HS d)} {q : KAmb d} :
    q ∈ kSusp κ U \ {kBase d} ↔
      q ∈ kModel κ d ∧ -1 < q.1 ∧ q.2 ≠ 0 ∧ rayNormalize (HS.pole d) q.2 ∈ U := by
  constructor
  · rintro ⟨hq, hqb⟩
    obtain ⟨σ, hσ, s, ⟨hs, hD⟩, rfl⟩ := mem_iUnion₂.1 hq
    have hE := kRay_subset_kE κ σ ⟨s, ⟨hs, hD⟩, rfl⟩
    have hs0 : 0 < s := by
      rcases hs.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd (by simp) hqb
    have hc : 0 < kS (κ * Causal.Flat.minkQ (s • (σ : Causal.Minkowski d))) * s :=
      mul_pos (kS_pos hD) hs0
    have h2 : (kExp κ (s • (σ : Causal.Minkowski d))).2 =
        (kS (κ * Causal.Flat.minkQ (s • (σ : Causal.Minkowski d))) * s) •
          (σ : Causal.Minkowski d) := by
      simp only [kExp, smul_smul]
    refine ⟨hE.1, hE.2, ?_, ?_⟩
    · rw [h2]; exact smul_ne_zero hc.ne' (raySphere_ne_zero σ)
    · rw [h2, rayNormalize_smul_of_pos _ (raySphere_ne_zero σ) hc, rayNormalize_raySphere]
      exact hσ
  · rintro ⟨hX, h1, h2, hU⟩
    have hE : q ∈ kE κ d := ⟨hX, h1⟩
    rw [← kExp_image_kDom] at hE
    obtain ⟨w, hw, rfl⟩ := hE
    have hw0 : w ≠ 0 := by rintro rfl; simp [kBase] at h2
    have hc := kS_pos hw
    set σ := rayNormalize (HS.pole d) w
    have hσ : rayNormalize (HS.pole d) (kExp κ w).2 = σ := by
      show rayNormalize _ (kS _ • w) = _
      rw [rayNormalize_smul_of_pos _ hw0 hc]
    rw [hσ] at hU
    have hw' : ‖w‖ • (σ : Causal.Minkowski d) = w := by
      rw [coe_rayNormalize _ hw0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
    refine ⟨mem_iUnion₂.2 ⟨σ, hU, ‖w‖, ⟨norm_nonneg _, by rw [hw']; exact hw⟩, ?_⟩, ?_⟩
    · simp only [hw']
    · rintro h
      rw [mem_singleton_iff] at h
      exact h2 (by rw [h]; rfl)

/-- **`e(U) ∖ {p₀}` is open in `X_κ`** for `U` open in `HSᵈ` (l.636). -/
theorem isOpen_kSusp_diff (κ : ℝ) {U : Set (HS d)} (hU : IsOpen U) :
    IsOpen {q : kModel κ d | (q : KAmb d) ∈ kSusp κ U \ {kBase d}} := by
  let S : Set (KAmb d) := {q | -1 < q.1} ∩ {q | q.2 ≠ 0}
  have hS : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_ne_fun continuous_snd
      continuous_const)
  have hf : ContinuousOn (fun q : KAmb d => rayNormalize (HS.pole d) q.2) S := fun q hq =>
    ((continuousAt_rayNormalize _ hq.2).comp continuous_snd.continuousAt).continuousWithinAt
  have hO := hf.isOpen_inter_preimage hS hU
  convert hO.preimage continuous_subtype_val using 1
  ext q
  simp only [mem_setOf_eq, mem_preimage, mem_inter_iff, S]
  rw [mem_kSusp_diff_iff]
  exact ⟨fun h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨q.2, h.1.1, h.1.2, h.2⟩⟩

/-- `diag(1, A)` sends `e(σ)` onto `e(A σ)`. -/
theorem kLin_image_kRay (κ : ℝ) (A : Causal.Flat.lorentz d) (σ : HS d) :
    kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) '' kRay κ σ = kRay κ (A • σ) := by
  set L := (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d)
  have hA := A.2
  set c := ‖L σ‖
  have hc : 0 < c := norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff L).2 (raySphere_ne_zero σ))
  have key : ∀ t : ℝ, t • ((A • σ : HS d) : Causal.Minkowski d) = L ((t * c⁻¹) • σ) := by
    intro t
    rw [coe_hs_smul, map_smul, smul_smul]
  have hD : ∀ s : ℝ, L (s • (σ : Causal.Minkowski d)) ∈ kDom κ d ↔
      s • (σ : Causal.Minkowski d) ∈ kDom κ d := fun s => by
    show κ * _ < _ ↔ κ * _ < _
    rw [Causal.Flat.lorentz.minkQ_apply hA]
  ext q
  constructor
  · rintro ⟨_, ⟨s, ⟨hs, hsD⟩, rfl⟩, rfl⟩
    refine ⟨s * c, ⟨mul_nonneg hs hc.le, ?_⟩, ?_⟩
    · rw [key, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one, hD]; exact hsD
    · simp only
      rw [key, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one, kExp_lorentz κ hA]
  · rintro ⟨t, ⟨ht, htD⟩, rfl⟩
    refine ⟨kExp κ ((t * c⁻¹) • (σ : Causal.Minkowski d)),
      ⟨t * c⁻¹, ⟨mul_nonneg ht (inv_nonneg.2 hc.le), ?_⟩, rfl⟩, ?_⟩
    · rw [key, hD] at htD; exact htD
    · simp only
      rw [key, kExp_lorentz κ hA]

/-- **`diag(1, A)` sends `e(U)` onto `e(A U)`**: the gluing maps `g_ij ∈ SO₀(1,2)` of l.640–649
induce identifications of the `e(U_i)`. -/
theorem kLin_image_kSusp (κ : ℝ) (A : Causal.Flat.lorentz d) (U : Set (HS d)) :
    kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) '' kSusp κ U =
      kSusp κ ((A • ·) '' U) := by
  unfold kSusp
  rw [image_iUnion₂]
  ext q
  simp only [mem_iUnion₂, mem_image, kLin_image_kRay, exists_prop]
  constructor
  · rintro ⟨σ, hσ, hq⟩; exact ⟨A • σ, ⟨σ, hσ, rfl⟩, hq⟩
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hq⟩; exact ⟨σ, hσ, hq⟩

/-! ### The instance `κ = −1`: AdS -/

theorem minkQ_nonneg_of_mem_closure_deSitter {σ : HS d}
    (hσ : σ ∈ closure (HS.piece d .deSitter)) : 0 ≤ Causal.Flat.minkQ (σ : Causal.Minkowski d) := by
  have hc : IsClosed {σ : HS d | 0 ≤ Causal.Flat.minkQ (σ : Causal.Minkowski d)} :=
    isClosed_le continuous_const (Causal.Flat.continuous_minkQ.comp continuous_subtype_val)
  have hsub : HS.piece d .deSitter ⊆
      {σ : HS d | 0 ≤ Causal.Flat.minkQ (σ : Causal.Minkowski d)} := fun τ hτ =>
    le_of_lt (show 0 < Causal.Flat.minkQ (τ : Causal.Minkowski d) from hτ)
  exact closure_minimal hsub hc hσ

theorem minkQ_neg_of_mem_hyp {σ : HS d}
    (hσ : σ ∈ HS.piece d .hypPlus ∪ HS.piece d .hypMinus) :
    Causal.Flat.minkQ (σ : Causal.Minkowski d) < 0 := by
  rcases hσ with h | h
  · exact h.2
  · have := h.2; rwa [Causal.Flat.minkQ_neg] at this

/-- **AdS, `v` in the closure of `dSᵈ`** (l.630): `e(v)` is the whole geodesic ray. -/
theorem kRay_neg_one_of_mem_closure_deSitter {σ : HS d}
    (hσ : σ ∈ closure (HS.piece d .deSitter)) :
    kRay (-1) σ = (fun s : ℝ => kExp (-1) (s • (σ : Causal.Minkowski d))) '' Ici 0 :=
  kRay_of_nonpos (by have := minkQ_nonneg_of_mem_closure_deSitter hσ; linarith)

/-- **AdS, `v ∈ ℍᵈ±`** (l.630–632): `e(v)` is the radial geodesic on `[0, π/√(−Q(σ))[`, up to
the first conjugate parameter, excluded. -/
theorem kRay_neg_one_timelike {σ : HS d} (hσ : σ ∈ HS.piece d .hypPlus ∪ HS.piece d .hypMinus) :
    kRay (-1) σ = (fun s : ℝ => kExp (-1) (s • (σ : Causal.Minkowski d))) ''
      Ico 0 (π / √(-Causal.Flat.minkQ (σ : Causal.Minkowski d))) := by
  have h := minkQ_neg_of_mem_hyp hσ
  have := kRay_of_pos (κ := -1) (σ := σ) (by linarith)
  rwa [neg_one_mul] at this

/-- The conjugate parameters along a time-like radial geodesic of AdS are the multiples
`n π/√(−Q(σ))`, `n ≥ 1`. -/
theorem isKConjugate_neg_one_iff {σ : HS d}
    (hσ : σ ∈ HS.piece d .hypPlus ∪ HS.piece d .hypMinus) {s : ℝ} :
    IsKConjugate (-1 * Causal.Flat.minkQ (σ : Causal.Minkowski d)) s ↔
      ∃ n : ℕ, 0 < n ∧ s = n * (π / √(-Causal.Flat.minkQ (σ : Causal.Minkowski d))) := by
  have h := minkQ_neg_of_mem_hyp hσ
  rw [isKConjugate_iff_of_pos (by linarith), neg_one_mul]
  simp only [mul_div_assoc]

/-- No point of `e(v)` is conjugate to `p₀`. -/
theorem kRay_neg_one_no_conjugate {σ : HS d}
    (hσ : σ ∈ HS.piece d .hypPlus ∪ HS.piece d .hypMinus) {s : ℝ}
    (hs : s ∈ Ico 0 (π / √(-Causal.Flat.minkQ (σ : Causal.Minkowski d)))) :
    ¬ IsKConjugate (-1 * Causal.Flat.minkQ (σ : Causal.Minkowski d)) s := by
  have h := minkQ_neg_of_mem_hyp hσ
  have hsD : s • (σ : Causal.Minkowski d) ∈ kDom (-1) d := by
    rw [smul_mem_kDom_iff_of_pos hs.1 (by linarith), neg_one_mul]; exact hs.2
  rcases hs.1.lt_or_eq with hs0 | rfl
  · exact (smul_mem_kDom_iff hs.1).1 hsD s ⟨hs0, le_rfl⟩
  · exact fun hc => lt_irrefl _ hc.1

/-- **The first conjugate point is `−p₀`**: `exp_{−1}(π/√(−Q(σ)) σ) = −p₀`, for every
time-like `σ` (both `p⁺` and `p⁻` project to `−p₀` in the quadric). -/
theorem kExp_neg_one_first_conjugate {σ : HS d}
    (hσ : σ ∈ HS.piece d .hypPlus ∪ HS.piece d .hypMinus) :
    kExp (-1) ((π / √(-Causal.Flat.minkQ (σ : Causal.Minkowski d))) • (σ : Causal.Minkowski d)) =
      -kBase d := by
  have h := minkQ_neg_of_mem_hyp hσ
  have ha : 0 < -1 * Causal.Flat.minkQ (σ : Causal.Minkowski d) := by linarith
  have hsa := Real.sqrt_pos.2 ha
  rw [kExp_smul, kC_mul_sq_of_pos ha, kJac_of_pos ha, neg_one_mul, mul_div_cancel₀ _
    (by rw [← neg_one_mul]; exact hsa.ne'), Real.cos_pi, Real.sin_pi, zero_div, zero_smul]
  simp [kBase]

/-- `e(v)` runs from `p₀` to the first conjugate point `−p₀`: the radial geodesic tends to
`−p₀` at the end of its parameter interval. -/
theorem tendsto_kExp_neg_one_first_conjugate {σ : HS d}
    (hσ : σ ∈ HS.piece d .hypPlus ∪ HS.piece d .hypMinus) :
    Tendsto (fun s : ℝ => kExp (-1) (s • (σ : Causal.Minkowski d)))
      (𝓝[<] (π / √(-Causal.Flat.minkQ (σ : Causal.Minkowski d)))) (𝓝 (-kBase d)) := by
  have hc := ((kGeodesic_hasDerivAt (-1) (σ : Causal.Minkowski d)
    (π / √(-Causal.Flat.minkQ (σ : Causal.Minkowski d)))).1).continuousAt
  rw [ContinuousAt, kExp_neg_one_first_conjugate hσ] at hc
  exact tendsto_nhdsWithin_of_tendsto_nhds hc

/-- `−p₀` is not in `e(HSᵈ)`: `E_{−1}(p₀)` embeds in AdS. -/
theorem neg_kBase_not_mem_kSusp_neg_one : -kBase d ∉ kSusp (-1) (univ : Set (HS d)) := by
  rw [kSusp_univ]
  rintro ⟨_, h⟩
  simp [kBase] at h

/-- **The closed-segment reading of l.631–632 fails**: were the first conjugate point `−p₀`
included in `e(v)`, `e(HSᵈ) ∖ {p₀} = (E_{−1}(p₀) ∪ {−p₀}) ∖ {p₀}` would not be open in AdS
(`d ≥ 1`), against l.636. -/
theorem closedSegment_not_isOpen (hd : 0 < d) :
    ¬ IsOpen {q : kModel (-1) d | (q : KAmb d) ∈ (kE (-1) d ∪ {-kBase d}) \ {kBase d}} := by
  intro hO
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let f : ℝ → kModel (-1) d := fun ε =>
    ⟨(-Real.cosh ε, (0, Real.sinh ε • e)), by
      show kForm (-1) _ = 1
      simp only [kForm, Causal.Flat.minkQ, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
      have := Real.cosh_sq ε
      linear_combination this⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0 : f 0 ∈ {q : kModel (-1) d | (q : KAmb d) ∈ (kE (-1) d ∪ {-kBase d}) \ {kBase d}} := by
    refine ⟨Or.inr ?_, ?_⟩
    · simp [f, kBase]
    · norm_num [f, kBase]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hf) 0 h0
  have hmem := hball (show r / 2 ∈ Metric.ball (0 : ℝ) r by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have hε : r / 2 ≠ 0 := by positivity
  rcases hmem.1 with h | h
  · have := h.2
    simp only [f] at this
    linarith [Real.one_lt_cosh.2 hε]
  · rw [mem_singleton_iff] at h
    have h2 := congrArg (fun q : KAmb d => q.2.2) h
    simp only [f, kBase, Prod.neg_mk, neg_zero, Prod.snd_zero] at h2
    rw [smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact hε (Real.sinh_eq_zero.1 h2)
    · rw [h2, norm_zero] at he; exact zero_ne_one he

/-! ### The instance `κ = 0`: `E^{1,d}` -/

@[simp] theorem kExp_zero_left (w : Causal.Minkowski d) : kExp 0 w = (1, w) := by
  simp [kExp]

/-- At `κ = 0` every `e(σ)` is the whole ray `{(1, s σ) : s ≥ 0}`. -/
theorem kRay_zero (σ : HS d) :
    kRay 0 σ = (fun s : ℝ => ((1 : ℝ), s • (σ : Causal.Minkowski d))) '' Ici 0 := by
  rw [kRay_of_nonpos (by simp)]
  simp only [kExp_zero_left]

theorem mem_kE_zero_iff {p : KAmb d} : p ∈ kE 0 d ↔ p.1 = 1 := by
  simp only [kE, kModel, kForm, zero_mul, add_zero, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases sq_eq_one_iff.1 h1 with h | h
    · exact h
    · linarith
  · intro h; rw [h]; norm_num

theorem kE_zero : kE 0 d = {p | p.1 = 1} := by
  ext p
  simp only [kE, kModel, kForm, zero_mul, add_zero, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases sq_eq_one_iff.1 h1 with h | h
    · exact h
    · linarith
  · intro h; rw [h]; norm_num

/-- **`e(HSᵈ) = {1} × ℝ^{1,d} = E^{1,d}`** at `κ = 0`. -/
theorem kSusp_univ_zero : kSusp 0 (univ : Set (HS d)) = {p | p.1 = 1} := by
  rw [kSusp_univ, kE_zero]

/-- `E_0(p₀) ≃ₜ E^{1,d}`, `(1, w) ↦ w`. -/
def kEZeroHomeo (d : ℕ) : kE 0 d ≃ₜ Causal.Minkowski d where
  toFun p := (p : KAmb d).2
  invFun w := ⟨(1, w), mem_kE_zero_iff.2 rfl⟩
  left_inv p := Subtype.ext (Prod.ext (mem_kE_zero_iff.1 p.2).symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := by fun_prop

/-- At `κ = 0` the stabiliser acts on `E^{1,d}` linearly, by `A`. -/
theorem kEZeroHomeo_kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (w : Causal.Minkowski d) :
    kLin A (((kEZeroHomeo d).symm w : kE 0 d) : KAmb d) = (((kEZeroHomeo d).symm (A w)) : KAmb d) :=
  rfl

/-- The translation `(x₀, w) ↦ (x₀, w + x₀ a)`, a transvection. -/
def kTransl (a : Causal.Minkowski d) : KAmb d ≃ₗ[ℝ] KAmb d :=
  LinearEquiv.transvection (f := LinearMap.fst ℝ ℝ (Causal.Minkowski d)) (v := (0, a)) (by simp)

@[simp] theorem kTransl_apply (a : Causal.Minkowski d) (p : KAmb d) :
    kTransl a p = (p.1, p.2 + p.1 • a) := by
  refine Prod.ext ?_ ?_ <;> simp [kTransl, LinearMap.transvection.apply]

/-- **Translations lie in `G_0`.** -/
theorem kTransl_mem_kGroup (a : Causal.Minkowski d) : kTransl a ∈ kGroup 0 d := by
  have hv : ∀ p ∈ kModel 0 d, ∀ v, kPolar 0 p v = 0 → v.1 = 0 := fun p hp v hv => by
    have h1 : p.1 ^ 2 = 1 := by simpa [kModel, kForm] using hp
    have h2 : p.1 * v.1 = 0 := by simpa [kPolar] using hv
    rcases mul_eq_zero.1 h2 with h | h
    · rw [h] at h1; norm_num at h1
    · exact h
  refine ⟨fun p => by simp [kForm], fun p hp v ht => ?_, ?_, fun p hp v ht hf => ?_⟩
  · have := hv p hp v ht
    simp [kMetric, this]
  · have := LinearEquiv.transvection.det_eq_one
      (f := LinearMap.fst ℝ ℝ (Causal.Minkowski d)) (v := ((0 : ℝ), a)) (by simp)
    rw [← Units.val_inj, LinearEquiv.coe_det] at this
    exact this
  · have h0 := hv p hp v ht
    refine ⟨by simpa [kMetric, h0] using hf.1, ?_⟩
    have := hf.2
    simp only [kTime, le_refl, if_true, kTransl_apply, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul, h0] at this ⊢
    nlinarith

/-- **`Isom(E^{1,d}) ⊂ G_0`**: the isometry `g` of `E^{1,d}` as `(x₀, w) ↦ (x₀, L w + x₀ g(0))`. -/
def kOfIsom (g : Causal.Flat.isom d) : KAmb d ≃ₗ[ℝ] KAmb d :=
  kTransl ((g : Causal.Minkowski d ≃ᵃ[ℝ] Causal.Minkowski d) 0) *
    kLin (g : Causal.Minkowski d ≃ᵃ[ℝ] Causal.Minkowski d).linear

theorem kOfIsom_mem_kGroup (g : Causal.Flat.isom d) : kOfIsom g ∈ kGroup 0 d :=
  (kGroup 0 d).mul_mem (kTransl_mem_kGroup _) (kLin_mem_kGroup 0 g.2)

/-- `kOfIsom g` acts on the sheet `{1} × ℝ^{1,d}` as `g`. -/
theorem kOfIsom_apply_one (g : Causal.Flat.isom d) (w : Causal.Minkowski d) :
    kOfIsom g (1, w) = (1, (g : Causal.Minkowski d ≃ᵃ[ℝ] Causal.Minkowski d) w) := by
  have := Causal.Flat.isom_sub (g : Causal.Minkowski d ≃ᵃ[ℝ] Causal.Minkowski d) 0 w
  rw [sub_zero] at this
  simp only [kOfIsom, LinearEquiv.mul_apply, kLin_apply, kTransl_apply, one_smul]
  rw [← this, sub_add_cancel]

/-- **`−id ∈ G_κ`** for `κ ≤ 0` and `d` even (the antipodal map of AdS₃, central in `SO₀(2,2)`):
an element of `G_κ` moving `p₀`. -/
theorem neg_mem_kGroup {κ : ℝ} (hκ : κ ≤ 0) (hd : Even d) :
    LinearEquiv.neg ℝ ∈ kGroup κ d := by
  refine ⟨fun p => by simp [kForm], fun p _ v _ => by simp [kMetric], ?_,
    fun p _ v _ hf => ?_⟩
  · have : ((LinearEquiv.neg ℝ : KAmb d ≃ₗ[ℝ] KAmb d) : KAmb d →ₗ[ℝ] KAmb d) =
        (-1 : ℝ) • LinearMap.id := LinearMap.ext fun x => by simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    have he : Even (1 + (1 + d)) := by obtain ⟨k, hk⟩ := hd; exact ⟨k + 1, by omega⟩
    exact he.neg_one_pow
  · refine ⟨by simpa [kMetric] using hf.1, ?_⟩
    have := hf.2
    simp only [kTime, if_pos hκ, LinearEquiv.coe_neg, Pi.neg_apply, Prod.fst_neg,
      Prod.snd_neg] at this ⊢
    simp only [id]
    linarith

/-! ### The AdS time rotations -/

/-- `ℝ × ℝ^{1,d} ≃ ℂ × ℝᵈ`, `(x₀, t, x) ↦ (x₀ + i t, x)`. -/
def kPlane (d : ℕ) : KAmb d ≃ₗ[ℝ] ℂ × EuclideanSpace ℝ (Fin d) where
  toFun p := (⟨p.1, p.2.1⟩, p.2.2)
  map_add' _ _ := Prod.ext (Complex.ext rfl rfl) rfl
  map_smul' _ _ := Prod.ext (Complex.ext (by simp) (by simp)) rfl
  invFun q := (q.1.re, (q.1.im, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The time rotation of AdS** by `a ∈ 𝕊¹`: the rotation of the `(x₀, t)`-plane, the
one-parameter group generated by the Killing field `J` that defines the time orientation. -/
def kRot (a : Circle) : KAmb d ≃ₗ[ℝ] KAmb d :=
  (kPlane d).trans (((rotation a).toLinearEquiv.prodCongr
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))).trans (kPlane d).symm)

theorem kRot_apply (a : Circle) (p : KAmb d) :
    kRot a p = ((a : ℂ).re * p.1 - (a : ℂ).im * p.2.1, ((a : ℂ).im * p.1 + (a : ℂ).re * p.2.1,
      p.2.2)) := by
  simp [kRot, kPlane, rotation_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- **The AdS time rotations lie in `G_{−1}`**; `kRot a p₀ = (Re a, Im a, 0)`, so `G_{−1}` moves
`p₀` (along the time-like geodesic `kExp (−1) (θ e_t)`). -/
theorem kRot_mem_kGroup (a : Circle) : kRot a ∈ kGroup (-1) d := by
  have hn : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe a
    rw [Complex.normSq_apply] at this; linear_combination this
  have hF : ∀ p : KAmb d, kForm (-1) (kRot a p) = kForm (-1) p := fun p => by
    simp only [kForm, kRot_apply, Causal.Flat.minkQ]
    have e : ((a : ℂ).re * p.1 - (a : ℂ).im * p.2.1) ^ 2 +
        ((a : ℂ).im * p.1 + (a : ℂ).re * p.2.1) ^ 2 =
        ((a : ℂ).re ^ 2 + (a : ℂ).im ^ 2) * (p.1 ^ 2 + p.2.1 ^ 2) := by ring
    rw [hn, one_mul] at e
    linarith
  refine ⟨hF, fun p _ v _ => ?_, ?_, fun p _ v _ hf => ?_⟩
  · have h1 := kappa_mul_kMetric (κ := -1) (by norm_num) (kRot a v)
    have h2 := kappa_mul_kMetric (κ := -1) (by norm_num) v
    rw [hF] at h1; linarith
  · have : (kRot (d := d) a : KAmb d →ₗ[ℝ] KAmb d) = ((kPlane d).symm : ℂ × EuclideanSpace ℝ (Fin d) →ₗ[ℝ] KAmb d) ∘ₗ
        (LinearMap.prodMap ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) LinearMap.id) ∘ₗ
        ((kPlane d).symm.symm : KAmb d →ₗ[ℝ] ℂ × EuclideanSpace ℝ (Fin d)) :=
        LinearMap.ext fun _ => rfl
    rw [this, LinearMap.det_conj, LinearMap.det_prodMap, det_rotation, LinearMap.det_id, one_mul]
  · have hm : kMetric (-1) (kRot a v) = kMetric (-1) v := by
      have h1 := kappa_mul_kMetric (κ := -1) (by norm_num) (kRot a v)
      have h2 := kappa_mul_kMetric (κ := -1) (by norm_num) v
      rw [hF] at h1; linarith
    refine ⟨by rw [hm]; exact hf.1, ?_⟩
    have := hf.2
    have hle : (-1 : ℝ) ≤ 0 := by norm_num
    simp only [kTime, if_pos hle, kRot_apply] at this ⊢
    have key : ((a : ℂ).re * p.1 - (a : ℂ).im * p.2.1) * ((a : ℂ).im * v.1 + (a : ℂ).re * v.2.1) -
        ((a : ℂ).re * v.1 - (a : ℂ).im * v.2.1) * ((a : ℂ).im * p.1 + (a : ℂ).re * p.2.1) =
        p.1 * v.2.1 - v.1 * p.2.1 := by
      linear_combination (p.1 * v.2.1 - v.1 * p.2.1) * hn
    rw [key]; exact this

theorem kRot_kBase (a : Circle) : kRot a (kBase d) = ((a : ℂ).re, ((a : ℂ).im, 0)) := by
  simp [kRot_apply, kBase]

end GX
