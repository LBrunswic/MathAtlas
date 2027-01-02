import GX.BBS.RP1Circles

/-!
# A leaf of codimension `2` of `ℝ^{1,n}` is a line of `ℝ^{1,2}` times `ℝ^{n−2}`: the subspace, its stabiliser, its directions

Target `T-gx-leaf-reduction` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label), (1) to (3).
Source, by hand: `lectures/particles/PLAN.md`, « The lemma which carries dimension n+1 »; `papers/bbs/REVIEW.md` § D, the
table of the sheets. 0 `sorry`, standard axioms only. No row of a paper is claimed. The singular models are in
`GX.BBS.LeafModel`.

**Words.** The lecture notes say « sheet » for what is called a leaf here: the history of a particle. A particle of intrinsic
dimension `j` has a sheet of dimension `j + 1`; for a subspace of codimension `2` of `ℝ^{1,n}`, `j = n − 2`.

`V = ℝ^{1,n}` is `Causal.Minkowski n`, with the form `Causal.Flat.minkQ` and the group `SO₀(1, n) = Causal.Flat.lorentz n`; `n = 2 + m`.

## Main declarations (namespace `GX.Leaf`)

* **(1) The subspace.** `codim_two`, for `n ≥ 2` and `P` of codimension `2`, with no reference to a frame: `P` contains a positive
  definite `W` of dimension `n − 2`, and for each such `W`, `V = W ⊕ W^⊥`, `W^⊥` is isometric to `ℝ^{1,2}`, `P = W ⊕ ℝ p` with
  `p ∈ W^⊥`, `p ≠ 0`, and `P` is time-like, positive definite or degenerate exactly as `q(p) < 0`, `> 0`, `= 0`. Existence of `W`:
  the vectors of `P` of time coordinate `0` (`exists_isPosDef_le`).
* **Frames**, `Frame k m`: a linear isomorphism `F : ℝ^{1,k} × ℝᵐ → ℝ^{1,k+m}` which adds the forms and keeps the future. `F.leaf L = F(L × ℝᵐ)`,
  `F.euc = F(0 × ℝᵐ)`, `F.mink = F(ℝ^{1,k} × 0)`, its orthogonal. **Normal form** `exists_frame`: each positive definite subspace of dimension
  `m` of `ℝ^{1,k+m}`, `k ≥ 2`, is the image of `0 × ℝᵐ` by an element of `SO₀(1, k + m)`. `exists_frame_of_codim_two`: `P = F(ℝ p × ℝᵐ)`, `p` a ray of `ℝ^{1,2}`.
* **(2) The stabiliser and the directions.** `fixer P` is the pointwise stabiliser `Γ_P` in `SO₀(1, n)`, `Dir P` the sphere of the rays of `V/P`, on
  which it acts. `Frame.fixerEquiv : Γ_L ≃* Γ_{L ⊕ ℝᵐ}`, `Frame.dirHomeo : S(ℝ^{1,k}/L) ≃ₜ S(ℝ^{1,k+m}/(L ⊕ ℝᵐ))`, equivariant (`dirHomeo_smul`), for every
  subspace `L`. `exists_link_of_codim_two`: for `P` of codimension `2`, restriction to `W^⊥` is an isomorphism of `Γ_P` onto the group
  `Γ_p = GX.GammaP p` of the library, and the directions at `P` are the circle `ℓ(p) = GX.Link p`, with the same action.
* **The circles.** `isGXAtlas_leaf_iff`: the `(Γ_P, S(V/P))`-atlases of a circle are its `(Γ_p, ℓ(p))`-atlases; `leafCircle`: such a
  structure is a `GX.GammaLinkCircle`, so it has the types of the library.
* **(3) Codimension `3`.** `exists_link_of_codim_three`: for `W` positive definite of codimension `3`, `Γ_W` is the whole of `SO₀(1, 2)` and the
  directions are `HS²`, with the same action: the link is the one of a point of `ℝ^{1,2}`.
* **The orientation is not seen.** `Frame.exists_mirror`: for `m ≥ 1` each linear isometry of `ℝ^{1,k}` which keeps the future, of determinant
  `−1` too, extends to an element of `SO₀(1, k + m)` which preserves the Euclidean factor.
* **The affine group**, `Frame.isomExtend : Isom₀(ℝ^{1,k}) → Isom₀(ℝ^{1,k+m})`, `g ↦ g × id`.

## Hypothesis checklist

| target | here |
|---|---|
| `n ≥ 2`, `P` any subspace of codimension `2` | ✓ |
| `W` positive definite of dimension `n − 2` in `P` | ✓ it exists, and the rest holds for every such `W` |
| « `W^⊥` is a Minkowski space of dimension `2 + 1` » | ✓ an isometry of `ℝ^{1,2}` onto it, which keeps the future in a frame |
| « `P` is time-like, space-like or degenerate exactly as `p` is » | ✓ time-like: a vector of `P` has negative square; degenerate: a nonzero vector of `P` is orthogonal to `P` |
| « the pointwise stabiliser in the identity component » | ✓ of `SO₀(1, n)`, see SCOPE (a) |
| « carries the action on the rays of `V/P` to the action on the rays of `W^⊥/ℝ p` » | ✓ |
| « codimension `3`, positive definite » | ✓ |

## SCOPE (disclosed)

* **(a)** `SO₀(1, n)` is the group of the linear isometries which keep the future cone and have determinant `1`, as in the whole library;
  that it is the identity component of `O(1, n)` is not proved here (`GX.BBS.HSModel`, SCOPE (b)).
* **(b)** `W` is not unique and neither is `p`, which is a ray: `−p` gives the same `P`. So a leaf has a `(Γ_p, ℓ(p))`-circle up to
  this choice. In `GX.BBS.SheetType`: two choices differ by a linear isometry `T` of `ℝ^{1,2}` which keeps the future, orientation
  reversed or not, with `T p = ± p′` as rays (`exists_isometry_of_splittings`), and the class `{t, t⁻}` of the type
  (`GX.LinkType.antiClass`) does not depend on the choice (`sheetClass_eq`).
* **(c)** A time-like subspace of codimension `3`, whose link is spherical, and the null ones are not treated; the general
  `Frame.fixerEquiv` and `Frame.dirHomeo` apply to `L` of any dimension in `ℝ^{1,k}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through `GX.BBS.RP1Circles`.
-/

noncomputable section

open Set Filter Topology Module

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `ℝᵐ`. -/
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

/-- The form of `ℝ^{1,d}`. -/
local notation "𝐐" => Causal.Flat.minkQ

/-- Its polar form. -/
local notation "𝐁" => Causal.Flat.minkB

open Causal.Flat (minkOrth lorentz IsFutureCausal IsFutureTimelike timeUnit)

variable {d k m : ℕ}

/-! ## 1. Frames: `ℝ^{1,k} × ℝᵐ` in `ℝ^{1,k+m}` -/

variable (k m) in
/-- The standard splitting `ℝ^{1,k} × ℝᵐ ≃ ℝ^{1,k+m}`, `((t, x), w) ↦ (t, (x, w))`. -/
def split : (𝕄 k × 𝔼 m) ≃L[ℝ] 𝕄 (k + m) :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ (𝔼 k) (𝔼 m)).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr EuclideanSpace.finAddEquivProd.symm)

theorem split_fst (x : 𝕄 k × 𝔼 m) : (split k m x).1 = x.1.1 := rfl

theorem split_snd_castAdd (x : 𝕄 k × 𝔼 m) (i : Fin k) :
    (split k m x).2 (Fin.castAdd m i) = x.1.2 i := by
  show (EuclideanSpace.finAddEquivProd.symm (x.1.2, x.2)) (Fin.castAdd m i) = _
  simp [EuclideanSpace.finAddEquivProd]; rfl

theorem split_snd_natAdd (x : 𝕄 k × 𝔼 m) (i : Fin m) :
    (split k m x).2 (Fin.natAdd k i) = x.2 i := by
  show (EuclideanSpace.finAddEquivProd.symm (x.1.2, x.2)) (Fin.natAdd k i) = _
  simp [EuclideanSpace.finAddEquivProd]; rfl

/-- The standard splitting adds the forms. -/
theorem minkQ_split (x : 𝕄 k × 𝔼 m) : 𝐐 (split k m x) = 𝐐 x.1 + ‖x.2‖ ^ 2 := by
  unfold Causal.Flat.minkQ
  rw [split_fst, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [split_snd_castAdd, split_snd_natAdd]
  ring

variable (k m) in
/-- **A frame**: a linear isomorphism of `ℝ^{1,k} × ℝᵐ` onto `ℝ^{1,k+m}` which carries the form
`q(v) + ‖w‖²` to the form of `ℝ^{1,k+m}`, and the future cone of `ℝ^{1,k}` into the future cone. It may reverse the
orientation; the frames `(Frame.std k m).comp g`, `g ∈ SO₀(1, k + m)`, do not. -/
structure Frame where
  /-- the linear isomorphism -/
  toEquiv : (𝕄 k × 𝔼 m) ≃ₗ[ℝ] 𝕄 (k + m)
  minkQ_apply' : ∀ x, 𝐐 (toEquiv x) = 𝐐 x.1 + ‖x.2‖ ^ 2
  future' : ∀ v, IsFutureCausal v → IsFutureCausal (toEquiv (v, 0))

namespace Frame

instance : CoeFun (Frame k m) fun _ => (𝕄 k × 𝔼 m) → 𝕄 (k + m) := ⟨fun F => F.toEquiv⟩

variable (F : Frame k m)

theorem minkQ_apply (x : 𝕄 k × 𝔼 m) : 𝐐 (F x) = 𝐐 x.1 + ‖x.2‖ ^ 2 := F.minkQ_apply' x

/-- The polar form read in a frame. -/
theorem minkB_apply (x y : 𝕄 k × 𝔼 m) :
    𝐁 (F x) (F y) = 𝐁 x.1 y.1 + inner ℝ x.2 y.2 := by
  have h := F.minkQ_apply (x + y)
  have h1 : F (x + y) = F x + F y := map_add F.toEquiv x y
  rw [h1, Causal.Flat.minkQ_add, F.minkQ_apply, F.minkQ_apply, Prod.fst_add, Prod.snd_add,
    Causal.Flat.minkQ_add, norm_add_sq_real] at h
  linarith

theorem add_apply (x y : 𝕄 k × 𝔼 m) : F (x + y) = F x + F y := map_add F.toEquiv x y

theorem apply_eq (v : 𝕄 k) (w : 𝔼 m) : F (v, w) = F (v, 0) + F (0, w) := by
  rw [← F.add_apply]; simp

/-- The time unit of the Lorentzian factor is future time-like. -/
theorem isFutureTimelike_timeUnit : IsFutureTimelike (F (timeUnit k, 0)) := by
  have h := F.future' (timeUnit k) ⟨zero_le_one, by rw [Causal.Flat.minkQ_timeUnit]; norm_num⟩
  have hQ : 𝐐 (F (timeUnit k, 0)) < 0 := by
    rw [F.minkQ_apply, Causal.Flat.minkQ_timeUnit, norm_zero]; norm_num
  exact ⟨lt_of_le_of_ne h.1 fun h0 => absurd hQ
    (not_lt.2 (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm)), hQ⟩

theorem minkB_timeUnit (v : 𝕄 k) : 𝐁 v (timeUnit k) = -v.1 := by
  simp [Causal.Flat.minkB, timeUnit]

/-- The future causal vectors, read in the frame. -/
theorem isFutureCausal_apply_iff (x : 𝕄 k × 𝔼 m) :
    IsFutureCausal (F x) ↔ 0 ≤ x.1.1 ∧ 𝐐 x.1 + ‖x.2‖ ^ 2 ≤ 0 := by
  have hB : 𝐁 (F x) (F (timeUnit k, 0)) = -x.1.1 := by
    rw [F.minkB_apply, minkB_timeUnit, inner_zero_right, add_zero]
  have hT := F.isFutureTimelike_timeUnit
  constructor
  · intro h
    refine ⟨?_, by rw [← F.minkQ_apply]; exact h.2⟩
    have := Causal.Flat.minkB_nonpos_of_isFutureCausal h ⟨hT.1.le, hT.2.le⟩
    linarith
  · rintro ⟨h1, h2⟩
    have hQ : 𝐐 (F x) ≤ 0 := by rw [F.minkQ_apply]; exact h2
    refine ⟨le_of_not_gt fun h => ?_, hQ⟩
    have hw' : IsFutureCausal (-(F x)) := ⟨by simp; linarith, by simpa using hQ⟩
    have h0 : -(F x) ≠ 0 := fun h' => by
      have := congrArg Prod.fst h'; simp at this; linarith
    have := Causal.Flat.minkB_neg_of_future hw' h0 hT
    rw [Causal.Flat.minkB_neg_left, hB] at this
    linarith

variable (k m) in
/-- The standard frame. -/
def std : Frame k m where
  toEquiv := (split k m).toLinearEquiv
  minkQ_apply' := minkQ_split
  future' v hv := ⟨hv.1, by
    show 𝐐 (split k m (v, 0)) ≤ 0
    rw [minkQ_split]; simpa using hv.2⟩

/-- A frame followed by an isometry of `SO₀(1, k + m)`. -/
def comp (g : lorentz (k + m)) : Frame k m where
  toEquiv := F.toEquiv.trans g.1
  minkQ_apply' x := (Causal.Flat.lorentz.minkQ_apply g.2 _).trans (F.minkQ_apply x)
  future' v hv := Causal.Flat.lorentz.isFutureCausal_apply g.2 (F.future' v hv)

theorem comp_apply (g : lorentz (k + m)) (x : 𝕄 k × 𝔼 m) : F.comp g x = g.1 (F x) := rfl

/-! ### The subspaces `L ⊕ ℝᵐ` -/

/-- **The leaf over `L`**: the subspace `F(L × ℝᵐ)` of `ℝ^{1,k+m}`, `L` a subspace of `ℝ^{1,k}`. -/
def leaf (L : Submodule ℝ (𝕄 k)) : Submodule ℝ (𝕄 (k + m)) :=
  (L.prod ⊤).map (F.toEquiv : (𝕄 k × 𝔼 m) →ₗ[ℝ] 𝕄 (k + m))

/-- The Euclidean factor `F(0 × ℝᵐ)`. -/
def euc : Submodule ℝ (𝕄 (k + m)) := F.leaf ⊥

/-- The Lorentzian factor `F(ℝ^{1,k} × 0)`. -/
def mink : Submodule ℝ (𝕄 (k + m)) :=
  ((⊤ : Submodule ℝ (𝕄 k)).prod (⊥ : Submodule ℝ (𝔼 m))).map
    (F.toEquiv : (𝕄 k × 𝔼 m) →ₗ[ℝ] 𝕄 (k + m))

theorem apply_mem_leaf {L : Submodule ℝ (𝕄 k)} {x : 𝕄 k × 𝔼 m} : F x ∈ F.leaf L ↔ x.1 ∈ L := by
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← F.toEquiv.injective h]; exact hy.1
  · exact fun h => ⟨x, ⟨h, trivial⟩, rfl⟩

theorem apply_mem_euc {x : 𝕄 k × 𝔼 m} : F x ∈ F.euc ↔ x.1 = 0 := by
  rw [euc, F.apply_mem_leaf, Submodule.mem_bot]

theorem apply_mem_mink {x : 𝕄 k × 𝔼 m} : F x ∈ F.mink ↔ x.2 = 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← F.toEquiv.injective h]; exact hy.2
  · exact fun h => ⟨x, ⟨trivial, h⟩, rfl⟩

theorem exists_apply_eq (v : 𝕄 (k + m)) : ∃ x, F x = v := F.toEquiv.surjective v

/-- **The orthogonal of `L ⊕ ℝᵐ` is the orthogonal of `L` in `ℝ^{1,k}`.** -/
theorem apply_mem_minkOrth_leaf {L : Submodule ℝ (𝕄 k)} {x : 𝕄 k × 𝔼 m} :
    F x ∈ minkOrth (F.leaf L) ↔ x.1 ∈ minkOrth L ∧ x.2 = 0 := by
  rw [Causal.Flat.mem_minkOrth, Causal.Flat.mem_minkOrth]
  constructor
  · intro h
    refine ⟨fun w hw => ?_, ?_⟩
    · have := h (F (w, 0)) (F.apply_mem_leaf.2 hw)
      rw [F.minkB_apply, inner_zero_left, add_zero] at this
      exact this
    · have := h (F (0, x.2)) (F.apply_mem_leaf.2 L.zero_mem)
      rw [F.minkB_apply, Causal.Flat.minkB_zero_left, zero_add] at this
      exact inner_self_eq_zero.1 this
  · rintro ⟨h1, h2⟩ v hv
    obtain ⟨y, rfl⟩ := F.exists_apply_eq v
    rw [F.minkB_apply, h1 _ (F.apply_mem_leaf.1 hv), h2, inner_zero_right, add_zero]

/-- The orthogonal of the Euclidean factor is the Lorentzian one. -/
theorem minkOrth_euc : minkOrth F.euc = F.mink := by
  ext v
  obtain ⟨x, rfl⟩ := F.exists_apply_eq v
  rw [euc, F.apply_mem_minkOrth_leaf, F.apply_mem_mink]
  exact ⟨fun h => h.2, fun h => ⟨Causal.Flat.mem_minkOrth.2 fun w hw => by
    rw [(Submodule.mem_bot ℝ).1 hw, Causal.Flat.minkB_zero_left], h⟩⟩

/-- The two factors are complementary. -/
theorem isCompl_euc_mink : IsCompl F.euc F.mink := by
  refine ⟨Submodule.disjoint_def.2 fun v h1 h2 => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · obtain ⟨x, rfl⟩ := F.exists_apply_eq v
    have : x = 0 := Prod.ext (F.apply_mem_euc.1 h1) (F.apply_mem_mink.1 h2)
    rw [this]; exact map_zero F.toEquiv
  · obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    rw [F.apply_eq a b, add_comm (F (a, 0))]
    exact Submodule.add_mem_sup (F.apply_mem_euc.2 rfl) (F.apply_mem_mink.2 rfl)

theorem minkQ_pos_of_mem_euc {v : 𝕄 (k + m)} (hv : v ∈ F.euc) (h0 : v ≠ 0) : 0 < 𝐐 v := by
  obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
  have ha : a = 0 := F.apply_mem_euc.1 hv
  subst ha
  have hb : b ≠ 0 := fun h => h0 (by rw [h]; exact map_zero F.toEquiv)
  rw [F.minkQ_apply, Causal.Flat.minkQ_zero, zero_add]
  exact pow_pos (norm_pos_iff.2 hb) 2

/-- `dim F(L × ℝᵐ) = dim L + m`. -/
theorem finrank_leaf (L : Submodule ℝ (𝕄 k)) : finrank ℝ (F.leaf L) = finrank ℝ L + m := by
  have h1 : finrank ℝ (F.leaf L) = finrank ℝ (L.prod (⊤ : Submodule ℝ (𝔼 m))) :=
    LinearEquiv.finrank_map_eq F.toEquiv _
  let e : L.prod (⊤ : Submodule ℝ (𝔼 m)) ≃ₗ[ℝ] L × 𝔼 m :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, x.1.2)
      invFun := fun x => ⟨(x.1.1, x.2), x.1.2, trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [h1, e.finrank_eq, finrank_prod, finrank_euclideanSpace_fin]


/-- A subspace which contains the Euclidean factor is a leaf. -/
theorem eq_leaf_of_euc_le {P : Submodule ℝ (𝕄 (k + m))} (h : F.euc ≤ P) :
    P = F.leaf (P.comap ((F.toEquiv : (𝕄 k × 𝔼 m) →ₗ[ℝ] 𝕄 (k + m)) ∘ₗ LinearMap.inl ℝ _ _)) := by
  ext v
  obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
  have hb : F (0, b) ∈ P := h (F.apply_mem_euc.2 rfl)
  rw [F.apply_mem_leaf, F.apply_eq]
  exact P.add_mem_iff_left hb

end Frame

/-! ## 2. Every positive definite subspace is the Euclidean factor of a frame -/

/-- `𝐐` is positive definite on `W`. -/
def IsPosDef (W : Submodule ℝ (𝕄 d)) : Prop := ∀ w ∈ W, w ≠ 0 → 0 < 𝐐 w

/-- A linear isometry of `ℝᵈ` has determinant `1` or `−1`. -/
theorem det_eq_one_or (T : (𝔼 d) ≃ₗᵢ[ℝ] 𝔼 d) :
    LinearMap.det (T.toLinearEquiv : (𝔼 d) →ₗ[ℝ] 𝔼 d) = 1 ∨
      LinearMap.det (T.toLinearEquiv : (𝔼 d) →ₗ[ℝ] 𝔼 d) = -1 := by
  have h := Causal.Flat.det_sq_of_minkQ
    (A := (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (T.toLinearEquiv : (𝔼 d) →ₗ[ℝ] 𝔼 d)))
    (fun v => by
      show -v.1 ^ 2 + ‖T v.2‖ ^ 2 = -v.1 ^ 2 + ‖v.2‖ ^ 2
      rw [T.norm_map])
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h, one_pow])

/-- A subspace of `ℝ^{k+m}` of dimension `m` is the image of `0 × ℝᵐ` by a rotation, `k ≥ 1`. -/
theorem exists_rotation (hk : 1 ≤ k) (U : Submodule ℝ (𝔼 (k + m))) (hU : finrank ℝ U = m) :
    ∃ R : SpecialOrth (𝔼 (k + m)), ∀ w : 𝔼 m,
      (R : (𝔼 (k + m)) ≃ₗᵢ[ℝ] 𝔼 (k + m)) (split k m (0, w)).2 ∈ U := by
  let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hU)
  let v : Fin (k + m) → 𝔼 (k + m) := Fin.addCases (fun _ => 0) fun j => (b j : 𝔼 (k + m))
  have hv : ∀ j, v (Fin.natAdd k j) = b j := fun j => Fin.addCases_right j
  let s : Set (Fin (k + m)) := range (Fin.natAdd k)
  have hs : Orthonormal ℝ (s.restrict v) := by
    have h1 : Orthonormal ℝ fun j => (b j : 𝔼 (k + m)) :=
      b.orthonormal.comp_linearIsometry U.subtypeₗᵢ
    rw [orthonormal_iff_ite] at h1 ⊢
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    simp only [Set.restrict_apply, hv]
    rw [h1 i j]
    simp
  obtain ⟨c, hc⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let T : (𝔼 (k + m)) ≃ₗᵢ[ℝ] 𝔼 (k + m) := c.repr.symm
  have hT : ∀ w : 𝔼 m, T (split k m (0, w)).2 ∈ U := by
    intro w
    rw [show T (split k m (0, w)).2 = ∑ i, (split k m (0, w)).2 i • c i from
      (c.sum_repr_symm _).symm, Fin.sum_univ_add]
    refine U.add_mem (U.sum_mem fun i _ => ?_) (U.sum_mem fun i _ => ?_)
    · rw [split_snd_castAdd]; simp
    · rw [hc _ (mem_range_self i), hv]; exact U.smul_mem _ (b i).2
  rcases det_eq_one_or T with h1 | h1
  · exact ⟨⟨T, h1⟩, hT⟩
  let u : 𝔼 (k + m) := EuclideanSpace.single (Fin.castAdd m ⟨0, by omega⟩) 1
  have hu : u ≠ 0 := fun h => by
    have := congrArg (fun x : 𝔼 (k + m) => x (Fin.castAdd m ⟨0, by omega⟩)) h
    simp [u] at this
  let S : (𝔼 (k + m)) ≃ₗᵢ[ℝ] 𝔼 (k + m) := (ℝ ∙ u)ᗮ.reflection
  have hS : ∀ w : 𝔼 m, S (split k m (0, w)).2 = (split k m (0, w)).2 := fun w => by
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [u, EuclideanSpace.inner_single_left, split_snd_castAdd]
    simp
  refine ⟨⟨S.trans T, ?_⟩, fun w => ?_⟩
  · show LinearMap.det ((T.toLinearEquiv : (𝔼 (k + m)) →ₗ[ℝ] 𝔼 (k + m)) ∘ₗ
      (S.toLinearEquiv : (𝔼 (k + m)) →ₗ[ℝ] 𝔼 (k + m))) = 1
    rw [LinearMap.det_comp, h1, det_reflection_orthogonal_singleton hu]
    norm_num
  · show T (S (split k m (0, w)).2) ∈ U
    rw [hS]; exact hT w

/-- A positive definite subspace and its orthogonal are complementary. -/
theorem IsPosDef.isCompl {W : Submodule ℝ (𝕄 d)} (hpos : IsPosDef W) : IsCompl W (minkOrth W) := by
  have hd : Disjoint W (minkOrth W) := Submodule.disjoint_def.2 fun w h1 h2 => by
    by_contra h0
    have := hpos w h1 h0
    rw [Causal.Flat.minkQ_eq_minkB, Causal.Flat.mem_minkOrth.1 h2 w h1] at this
    exact lt_irrefl _ this
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 hd
  have := Submodule.finrank_le W
  rw [Causal.Flat.finrank_minkOrth, Causal.Flat.finrank_minkowski] at *
  omega

/-- The orthogonal of a positive definite subspace contains a future time-like vector. -/
theorem IsPosDef.exists_isFutureTimelike {W : Submodule ℝ (𝕄 d)} (hpos : IsPosDef W) :
    ∃ u ∈ minkOrth W, IsFutureTimelike u := by
  obtain ⟨w, hw, u, hu, h⟩ := Submodule.mem_sup.1
    ((hpos.isCompl.sup_eq_top ▸ Submodule.mem_top : timeUnit d ∈ W ⊔ minkOrth W))
  have hQw : 0 ≤ 𝐐 w := by
    by_cases h0 : w = 0
    · rw [h0, Causal.Flat.minkQ_zero]
    · exact (hpos w hw h0).le
  have hQ : 𝐐 u < 0 := by
    have h1 := Causal.Flat.minkQ_add w u
    rw [h, Causal.Flat.minkQ_timeUnit, Causal.Flat.mem_minkOrth.1 hu w hw] at h1
    linarith
  rcases Causal.Flat.isFutureTimelike_or_neg hQ with h1 | h1
  · exact ⟨u, hu, h1⟩
  · exact ⟨-u, (minkOrth W).neg_mem hu, h1⟩

/-- **Normal form**: a positive definite subspace of dimension `m` of `ℝ^{1,k+m}`, `k ≥ 2`, is the image by
an element of `SO₀(1, k + m)` of the standard one, `0 × ℝᵐ`. -/
theorem exists_frame (hk : 2 ≤ k) {W : Submodule ℝ (𝕄 (k + m))} (hW : finrank ℝ W = m)
    (hpos : IsPosDef W) : ∃ g : lorentz (k + m), ((Frame.std k m).comp g).euc = W := by
  obtain ⟨u, hu, hut⟩ := hpos.exists_isFutureTimelike
  have hu0 : u ≠ 0 := fun h => by have := hut.1; rw [h] at this; exact lt_irrefl _ this
  have hun : 0 < ‖u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hu0)
  obtain ⟨A, -, hA⟩ := HS.exists_smul_pole (d := k + m) (by omega)
    (σ := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (norm_inv_smul_self hu0)⟩)
    ((HS.isFutureTimelike_smul_iff hun).2 hut)
  obtain ⟨c, hc, hAc⟩ := linRaySmul_eq_iff.1 hA
  have hAt : A.1 (timeUnit (k + m)) = (c * ‖u‖⁻¹) • u := by
    rw [mul_smul]; exact hAc
  have h0 : ∀ v, A.1 v ∈ W → v.1 = 0 := fun v hv => by
    have h1 := Causal.Flat.minkB_map_of_minkQ (A := (A.1 : 𝕄 (k + m) →ₗ[ℝ] 𝕄 (k + m)))
      (fun v => Causal.Flat.lorentz.minkQ_apply A.2 v) v (timeUnit (k + m))
    have h2 : 𝐁 (A.1 v) (A.1 (timeUnit (k + m))) = 0 := by
      rw [hAt, Causal.Flat.minkB_smul_right, Causal.Flat.mem_minkOrth.1 hu _ hv, mul_zero]
    have h3 : 𝐁 v (timeUnit (k + m)) = -v.1 := Frame.minkB_timeUnit v
    have h4 := h1.symm.trans h2
    rw [h3] at h4; linarith
  let f : (𝔼 (k + m)) →ₗ[ℝ] 𝕄 (k + m) :=
    (A.1 : 𝕄 (k + m) →ₗ[ℝ] 𝕄 (k + m)) ∘ₗ LinearMap.inr ℝ ℝ (𝔼 (k + m))
  have hf : Function.Injective f := A.1.injective.comp LinearMap.inr_injective
  have hmap : (W.comap f).map f = W := by
    refine Submodule.map_comap_eq_self fun w hw => ?_
    have h1 := h0 (A.1.symm w) (by rw [A.1.apply_symm_apply]; exact hw)
    exact ⟨(A.1.symm w).2, by
      show A.1 (0, (A.1.symm w).2) = w
      rw [← h1]; exact A.1.apply_symm_apply w⟩
  have hU : finrank ℝ (W.comap f) = m := by
    have h1 := (Submodule.equivMapOfInjective f hf (W.comap f)).finrank_eq
    rw [hmap, hW] at h1
    exact h1
  obtain ⟨R, hR⟩ := exists_rotation (by omega) _ hU
  refine ⟨A * HS.rot R, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · intro v hv
    obtain ⟨⟨a, b⟩, rfl⟩ := Frame.exists_apply_eq ((Frame.std k m).comp (A * HS.rot R)) v
    have ha : a = 0 := (Frame.apply_mem_euc _).1 hv
    subst ha
    exact hR b
  · rw [Frame.euc, Frame.finrank_leaf, finrank_bot, zero_add, hW]

/-! ## 3. The leaves of codimension two -/

/-- The form is degenerate on `P`: a nonzero vector of `P` is orthogonal to `P`. -/
def IsDegenerate (P : Submodule ℝ (𝕄 d)) : Prop := ∃ v ∈ P, v ≠ 0 ∧ v ∈ minkOrth P

/-- `P` is time-like: it contains a vector of negative square. -/
def IsTimelike (P : Submodule ℝ (𝕄 d)) : Prop := ∃ v ∈ P, 𝐐 v < 0

/-- A subspace contains subspaces of every smaller dimension. -/
theorem exists_submodule_finrank_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : Submodule ℝ V) {j : ℕ} (h : j ≤ finrank ℝ K) : ∃ K' ≤ K, finrank ℝ K' = j := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank h
  have hb' := hb.map' K.subtype (Submodule.ker_subtype _)
  exact ⟨Submodule.span ℝ (range (K.subtype ∘ b)),
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (b i).2), by
      rw [finrank_span_eq_card hb', Fintype.card_fin]⟩

/-- **Every subspace of dimension `j + 1` contains a positive definite subspace of dimension `j`**: its
vectors of time coordinate `0` form a subspace of dimension at least `j`. -/
theorem exists_isPosDef_le {P : Submodule ℝ (𝕄 d)} {j : ℕ} (hP : finrank ℝ P = j + 1) :
    ∃ W ≤ P, finrank ℝ W = j ∧ IsPosDef W := by
  let f : P →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (𝔼 d) ∘ₗ P.subtype
  have h1 := f.finrank_range_add_finrank_ker
  have h2 : finrank ℝ (LinearMap.range f) ≤ 1 :=
    (Submodule.finrank_le _).trans (finrank_self ℝ).le
  obtain ⟨K, hK, hKj⟩ := exists_submodule_finrank_eq (LinearMap.ker f) (j := j) (by omega)
  refine ⟨K.map P.subtype, Submodule.map_subtype_le P K, ?_, ?_⟩
  · rw [← hKj]
    exact ((Submodule.equivMapOfInjective _ P.injective_subtype K).finrank_eq).symm
  · rintro _ ⟨w, hw, rfl⟩ h0
    have hw0 : (w : 𝕄 d).1 = 0 := hK hw
    refine lt_of_le_of_ne (Causal.Flat.minkQ_nonneg_of_fst_eq_zero hw0) fun h => h0 ?_
    exact Causal.Flat.eq_zero_of_fst_eq_zero hw0 h.symm.le

namespace Frame

variable (F : Frame k m)

/-- `F(L × ℝᵐ)` is time-like iff `L` is. -/
theorem isTimelike_leaf_iff (L : Submodule ℝ (𝕄 k)) : IsTimelike (F.leaf L) ↔ IsTimelike L := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨x, rfl⟩ := F.exists_apply_eq v
    rw [F.minkQ_apply] at h
    exact ⟨x.1, F.apply_mem_leaf.1 hv, by nlinarith [sq_nonneg ‖x.2‖]⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨F (v, 0), F.apply_mem_leaf.2 hv, by rw [F.minkQ_apply]; simpa using h⟩

/-- `F(L × ℝᵐ)` is positive definite iff `L` is. -/
theorem isPosDef_leaf_iff (L : Submodule ℝ (𝕄 k)) : IsPosDef (F.leaf L) ↔ IsPosDef L := by
  constructor
  · intro h v hv h0
    have := h (F (v, 0)) (F.apply_mem_leaf.2 hv) fun h' => h0
      (congrArg Prod.fst (F.toEquiv.map_eq_zero_iff.1 h'))
    rw [F.minkQ_apply] at this
    simpa using this
  · intro h v hv h0
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    rw [F.minkQ_apply]
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb => h0 (by rw [hb]; exact map_zero F.toEquiv)
      rw [Causal.Flat.minkQ_zero, zero_add]
      exact pow_pos (norm_pos_iff.2 hb) 2
    · exact add_pos_of_pos_of_nonneg (h a (F.apply_mem_leaf.1 hv) ha) (sq_nonneg _)

/-- `F(L × ℝᵐ)` is degenerate iff `L` is. -/
theorem isDegenerate_leaf_iff (L : Submodule ℝ (𝕄 k)) :
    IsDegenerate (F.leaf L) ↔ IsDegenerate L := by
  constructor
  · rintro ⟨v, hv, h0, h⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    obtain ⟨h1, h2⟩ := F.apply_mem_minkOrth_leaf.1 h
    have hb : b = 0 := h2
    subst hb
    exact ⟨a, F.apply_mem_leaf.1 hv, fun ha => h0 (by rw [ha]; exact map_zero F.toEquiv), h1⟩
  · rintro ⟨v, hv, h0, h⟩
    exact ⟨F (v, 0), F.apply_mem_leaf.2 hv, fun h' => h0
      (congrArg Prod.fst (F.toEquiv.map_eq_zero_iff.1 h')), F.apply_mem_minkOrth_leaf.2 ⟨h, rfl⟩⟩

end Frame

/-- A line is time-like, space-like or degenerate as its direction is. -/
theorem line_types {p : 𝕄 d} (hp : p ≠ 0) :
    (IsTimelike (ℝ ∙ p) ↔ 𝐐 p < 0) ∧ (IsPosDef (ℝ ∙ p) ↔ 0 < 𝐐 p) ∧
      (IsDegenerate (ℝ ∙ p) ↔ 𝐐 p = 0) := by
  have hm := Submodule.mem_span_singleton_self (R := ℝ) p
  refine ⟨⟨?_, fun h => ⟨p, hm, h⟩⟩, ⟨fun h => h p hm hp, ?_⟩, ⟨?_, fun h => ⟨p, hm, hp, ?_⟩⟩⟩
  · rintro ⟨v, hv, h⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [Causal.Flat.minkQ_smul] at h
    by_contra h'
    have := mul_nonneg (sq_nonneg c) (not_lt.1 h')
    linarith
  · intro h v hv h0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have hc : c ≠ 0 := fun hc => h0 (by rw [hc, zero_smul])
    rw [Causal.Flat.minkQ_smul]
    exact mul_pos (by positivity) h
  · rintro ⟨v, hv, h0, h⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have hc : c ≠ 0 := fun hc => h0 (by rw [hc, zero_smul])
    have h1 := Causal.Flat.mem_minkOrth_span_singleton.1 h
    rw [Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc
  · rw [Causal.Flat.mem_minkOrth_span_singleton, ← Causal.Flat.minkQ_eq_minkB, h]

/-- **A subspace of codimension `2` of `ℝ^{1,2+m}` is `ℝ p ⊕ ℝᵐ`, `p ∈ ℝ^{1,2}`.** Let `P` be of codimension `2`,
and `W ⊆ P` positive definite of dimension `m` (there is one, `exists_isPosDef_le`). There are a frame `F`, the
standard one followed by an element of `SO₀(1, 2 + m)`, and a ray `p` of `ℝ^{1,2}`, with `F(0 × ℝᵐ) = W`,
`F(ℝ^{1,2} × 0) = W^⊥` and `F(ℝ p × ℝᵐ) = P`. -/
theorem exists_frame_of_codim_two {P W : Submodule ℝ (𝕄 (2 + m))} (hP : finrank ℝ P = m + 1)
    (hWP : W ≤ P) (hW : finrank ℝ W = m) (hpos : IsPosDef W) :
    ∃ (g : lorentz (2 + m)) (p : HS 2), ((Frame.std 2 m).comp g).euc = W ∧
      ((Frame.std 2 m).comp g).mink = minkOrth W ∧
      ((Frame.std 2 m).comp g).leaf (ℝ ∙ (p : 𝕄 2)) = P := by
  obtain ⟨g, hg⟩ := exists_frame le_rfl hW hpos
  set F := (Frame.std 2 m).comp g
  have h1 := F.eq_leaf_of_euc_le (hg.trans_le hWP)
  set L := P.comap ((F.toEquiv : (𝕄 2 × 𝔼 m) →ₗ[ℝ] 𝕄 (2 + m)) ∘ₗ LinearMap.inl ℝ _ _)
  have h2 := F.finrank_leaf L
  rw [← h1, hP] at h2
  have h3 : finrank ℝ L = 1 := by omega
  obtain ⟨⟨v, hvL⟩, hv0, hv⟩ := finrank_eq_one_iff'.1 h3
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hn : ‖v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hv0')
  refine ⟨g, ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (norm_inv_smul_self hv0')⟩, hg,
    by rw [← hg, F.minkOrth_euc], ?_⟩
  rw [h1]
  congr 1
  show ℝ ∙ (‖v‖⁻¹ • v) = L
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hn)]
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 hvL) fun w hw => ?_
  obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
  exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩

/-- **The reduction, in words of linear algebra.** In `ℝ^{1,n}`, `n ≥ 2`, let `P` have codimension `2`. It contains
a positive definite subspace of dimension `n − 2`; and for each such `W`: `ℝ^{1,n} = W ⊕ W^⊥`, `W^⊥` with the
form is isometric to `ℝ^{1,2}`, and `P = W ⊕ ℝ p` with `p ∈ W^⊥`, `p ≠ 0`. `P` is time-like, positive definite or
degenerate exactly as `p` is time-like, space-like or light-like. -/
theorem codim_two {n : ℕ} (hn : 2 ≤ n) {P : Submodule ℝ (𝕄 n)} (hP : finrank ℝ P + 2 = n + 1) :
    (∃ W ≤ P, finrank ℝ W + 2 = n ∧ IsPosDef W) ∧
    ∀ W ≤ P, finrank ℝ W + 2 = n → IsPosDef W → IsCompl W (minkOrth W) ∧
      (∃ ι : 𝕄 2 ≃ₗ[ℝ] minkOrth W, ∀ v, 𝐐 (ι v : 𝕄 n) = 𝐐 v) ∧
      ∃ p ∈ minkOrth W, p ≠ 0 ∧ P = W ⊔ (ℝ ∙ p) ∧ Disjoint W (ℝ ∙ p) ∧
        (IsTimelike P ↔ 𝐐 p < 0) ∧ (IsPosDef P ↔ 0 < 𝐐 p) ∧ (IsDegenerate P ↔ 𝐐 p = 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  constructor
  · obtain ⟨W, h1, h2, h3⟩ := exists_isPosDef_le (P := P) (j := m) (by omega)
    exact ⟨W, h1, by omega, h3⟩
  intro W hWP hW hpos
  obtain ⟨g, p, h1, h2, h3⟩ := exists_frame_of_codim_two (by omega) hWP (by omega) hpos
  set F := (Frame.std 2 m).comp g
  have hp0 : (p : 𝕄 2) ≠ 0 := raySphere_ne_zero p
  have hm : F ((p : 𝕄 2), 0) ∈ minkOrth W := by rw [← h2]; exact F.apply_mem_mink.2 rfl
  have hQ : 𝐐 (F ((p : 𝕄 2), 0)) = 𝐐 (p : 𝕄 2) := by rw [F.minkQ_apply]; simp
  refine ⟨hpos.isCompl, ?_, F (p, 0), hm, fun h => hp0
    (congrArg Prod.fst (F.toEquiv.map_eq_zero_iff.1 h)), ?_, ?_, ?_⟩
  · let f : 𝕄 2 →ₗ[ℝ] minkOrth W :=
      ((F.toEquiv : (𝕄 2 × 𝔼 m) →ₗ[ℝ] 𝕄 (2 + m)) ∘ₗ LinearMap.inl ℝ _ _).codRestrict _
        fun v => by rw [← h2]; exact F.apply_mem_mink.2 rfl
    refine ⟨LinearEquiv.ofBijective f ⟨fun v w h => ?_, fun ⟨v, hv⟩ => ?_⟩, fun v => ?_⟩
    · exact congrArg Prod.fst (F.toEquiv.injective (congrArg Subtype.val h))
    · rw [← h2] at hv
      obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
      have hb : b = 0 := F.apply_mem_mink.1 hv
      subst hb
      exact ⟨a, rfl⟩
    · show 𝐐 (F (v, 0)) = 𝐐 v
      rw [F.minkQ_apply]; simp
  · refine le_antisymm (fun v hv => ?_) (sup_le hWP ((Submodule.span_singleton_le_iff_mem _ _).2 ?_))
    · rw [← h3] at hv
      obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (F.apply_mem_leaf.1 hv)
      have hc : c • (p : 𝕄 2) = a := hc
      rw [F.apply_eq a b, add_comm (F (a, 0))]
      refine Submodule.add_mem_sup (by rw [← h1]; exact F.apply_mem_euc.2 rfl)
        (Submodule.mem_span_singleton.2 ⟨c, ?_⟩)
      rw [← hc]
      exact ((map_smul F.toEquiv c ((p : 𝕄 2), (0 : 𝔼 m))).symm).trans (by simp)
    · rw [← h3]; exact F.apply_mem_leaf.2 (Submodule.mem_span_singleton_self _)
  · exact hpos.isCompl.disjoint.mono_right ((Submodule.span_singleton_le_iff_mem _ _).2 hm)
  · obtain ⟨l1, l2, l3⟩ := line_types hp0
    rw [hQ, ← h3, F.isTimelike_leaf_iff, F.isPosDef_leaf_iff, F.isDegenerate_leaf_iff]
    exact ⟨l1, l2, l3⟩

/-! ## 4. The pointwise stabiliser of a subspace, and its directions -/

/-- Every subspace is closed, so the quotients are normed. -/
instance isClosed_submodule (P : Submodule ℝ (𝕄 d)) : IsClosed (P : Set (𝕄 d)) :=
  Submodule.closed_of_finiteDimensional _

/-- **`Γ_P`, the pointwise stabiliser of `P`** in `SO₀(1, d)`. -/
def fixer (P : Submodule ℝ (𝕄 d)) : Subgroup (lorentz d) where
  carrier := {A | ∀ v ∈ P, A.1 v = v}
  one_mem' _ _ := rfl
  mul_mem' {A B} hA hB v hv := by
    show A.1 (B.1 v) = v
    rw [hB v hv, hA v hv]
  inv_mem' {A} hA v hv := by
    show A.1.symm v = v
    rw [LinearEquiv.symm_apply_eq, hA v hv]

theorem mem_fixer {P : Submodule ℝ (𝕄 d)} {A : lorentz d} : A ∈ fixer P ↔ ∀ v ∈ P, A.1 v = v :=
  Iff.rfl

/-- **`S(V/P)`, the directions at `P`**: the rays of `ℝ^{1,d}/P`. For `P = ℝ p` it is the circle `ℓ(p)`,
`GX.Link p`. -/
abbrev Dir (P : Submodule ℝ (𝕄 d)) : Type := RaySphere (𝕄 d ⧸ P)

/-- The action of `Γ_P` on `ℝ^{1,d}/P`. -/
def fixer.tangent {P : Submodule ℝ (𝕄 d)} (A : fixer P) : (𝕄 d ⧸ P) ≃ₗ[ℝ] 𝕄 d ⧸ P :=
  Submodule.Quotient.equiv P P A.1.1 (by
    refine le_antisymm ?_ fun v hv => ⟨v, hv, A.2 v hv⟩
    rintro _ ⟨v, hv, rfl⟩
    show A.1.1 v ∈ P
    rw [A.2 v hv]; exact hv)

theorem fixer.tangent_mk {P : Submodule ℝ (𝕄 d)} (A : fixer P) (v : 𝕄 d) :
    fixer.tangent A (Submodule.Quotient.mk v) = Submodule.Quotient.mk (A.1.1 v) := rfl

/-- **`Γ_P` acts on the directions at `P`.** -/
instance (P : Submodule ℝ (𝕄 d)) : MulAction (fixer P) (Dir P) where
  smul A σ := linRaySmul (fixer.tangent A) σ
  one_smul σ := by
    have h : fixer.tangent (1 : fixer P) = 1 := LinearEquiv.ext fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H v => rfl
    show linRaySmul (fixer.tangent 1) σ = σ
    rw [h]; exact linRaySmul_one σ
  mul_smul A B σ := by
    have h : fixer.tangent (A * B) = fixer.tangent A * fixer.tangent B := LinearEquiv.ext fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H v => rfl
    show linRaySmul (fixer.tangent (A * B)) σ = _
    rw [h, linRaySmul_mul]; rfl

theorem fixer_smul_def {P : Submodule ℝ (𝕄 d)} (A : fixer P) (σ : Dir P) :
    A • σ = linRaySmul (fixer.tangent A) σ := rfl

instance (P : Submodule ℝ (𝕄 d)) : ContinuousConstSMul (fixer P) (Dir P) :=
  ⟨fun A => continuous_linRaySmul (fixer.tangent A)⟩

/-- The pointwise stabiliser of the line `ℝ p` is the group `Γ_p` of the library. -/
theorem fixer_span (p : HS 2) : fixer (ℝ ∙ (p : 𝕄 2)) = GammaP p := by
  ext A
  refine ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h v hv => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [map_smul]
  exact congrArg (c • ·) h

/-- The pointwise stabiliser of `0` is the whole group. -/
theorem fixer_bot : fixer (⊥ : Submodule ℝ (𝕄 d)) = ⊤ := by
  refine eq_top_iff.2 fun A _ v hv => ?_
  rw [(Submodule.mem_bot ℝ).1 hv, map_zero]

/-- Two rays are equal when one is a positive multiple of the other. -/
theorem ray_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ τ : RaySphere V} {c : ℝ}
    (hc : 0 < c) (h : (σ : V) = c • (τ : V)) : σ = τ := by
  have h1 := norm_raySphere σ
  rw [h, norm_smul, norm_raySphere, mul_one, Real.norm_of_nonneg hc.le] at h1
  exact Subtype.ext (by rw [h, h1, one_smul])

/-- The homeomorphism of rays of a linear isomorphism which conjugates `A` to `B` conjugates their actions. -/
theorem raySphereHomeomorph_linRaySmul {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (L : V ≃ₗ[ℝ] W) {A : V ≃ₗ[ℝ] V} {B : W ≃ₗ[ℝ] W} (h : ∀ v, L (A v) = B (L v)) (σ : RaySphere V) :
    raySphereHomeomorph L (linRaySmul A σ) = linRaySmul B (raySphereHomeomorph L σ) := by
  obtain ⟨a, ha, h1⟩ := linRaySmul_eq_iff.1 (rfl : linRaySmul A σ = _)
  obtain ⟨b, hb, h2⟩ := linRaySmul_eq_iff.1 (rfl : linRaySmul B (raySphereHomeomorph L σ) = _)
  have c1 : ((raySphereHomeomorph L σ : RaySphere W) : W) = ‖L σ‖⁻¹ • L σ := rfl
  have c2 : ((raySphereHomeomorph L (linRaySmul A σ) : RaySphere W) : W) =
    ‖L (linRaySmul A σ)‖⁻¹ • L (linRaySmul A σ) := rfl
  have n1 : 0 < ‖L σ‖⁻¹ := inv_pos.2 (norm_pos_iff.2
    ((LinearEquiv.map_ne_zero_iff L).2 (raySphere_ne_zero σ)))
  have n2 : 0 < ‖L (linRaySmul A σ)‖⁻¹ := inv_pos.2 (norm_pos_iff.2
    ((LinearEquiv.map_ne_zero_iff L).2 (raySphere_ne_zero _)))
  have e1 : L (linRaySmul A σ) = a⁻¹ • B (L σ) := by
    rw [← h, h1, map_smul, inv_smul_smul₀ ha.ne']
  have e2 : B (L σ) = (‖L σ‖ * b) • ((linRaySmul B (raySphereHomeomorph L σ) : RaySphere W) : W) := by
    rw [mul_smul, ← h2, c1, map_smul, smul_inv_smul₀ (inv_pos.1 n1).ne']
  refine ray_ext (c := ‖L (linRaySmul A σ)‖⁻¹ * (a⁻¹ * (‖L σ‖ * b))) ?_ ?_
  · exact mul_pos n2 (mul_pos (inv_pos.2 ha) (mul_pos (inv_pos.1 n1) hb))
  · rw [c2, e1, e2, smul_smul, smul_smul]
    congr 1
    ring

namespace Frame

variable (F : Frame k m)

/-- The linear map `F ∘ (B × id) ∘ F⁻¹`. -/
def extendLin (B : 𝕄 k ≃ₗ[ℝ] 𝕄 k) : 𝕄 (k + m) ≃ₗ[ℝ] 𝕄 (k + m) :=
  F.toEquiv.symm.trans ((B.prodCongr (LinearEquiv.refl ℝ (𝔼 m))).trans F.toEquiv)

theorem extendLin_apply (B : 𝕄 k ≃ₗ[ℝ] 𝕄 k) (v : 𝕄 k) (w : 𝔼 m) :
    F.extendLin B (F (v, w)) = F (B v, w) := by
  show F.toEquiv (B (F.toEquiv.symm (F.toEquiv (v, w))).1, (F.toEquiv.symm (F.toEquiv (v, w))).2) = _
  rw [LinearEquiv.symm_apply_apply]

/-- `B × id` has the determinant of `B`. -/
theorem det_extendLin (B : 𝕄 k ≃ₗ[ℝ] 𝕄 k) :
    LinearMap.det (F.extendLin B : 𝕄 (k + m) →ₗ[ℝ] 𝕄 (k + m)) =
      LinearMap.det (B : 𝕄 k →ₗ[ℝ] 𝕄 k) := by
  have h := LinearMap.det_conj (LinearMap.prodMap (B : 𝕄 k →ₗ[ℝ] 𝕄 k) (LinearMap.id : (𝔼 m) →ₗ[ℝ] 𝔼 m))
    F.toEquiv
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h
  exact h

/-- `B × id` is in `SO₀(1, k + m)` iff `B` is in `SO₀(1, k)`. -/
theorem extendLin_mem_iff {B : 𝕄 k ≃ₗ[ℝ] 𝕄 k} : F.extendLin B ∈ lorentz (k + m) ↔ B ∈ lorentz k := by
  constructor
  · intro h
    have hQ : ∀ v, 𝐐 (B v) = 𝐐 v := fun v => by
      have := Causal.Flat.lorentz.minkQ_apply h (F (v, 0))
      rw [F.extendLin_apply, F.minkQ_apply, F.minkQ_apply] at this
      simpa using this
    refine ⟨hQ, fun v hv => ?_, by rw [← F.det_extendLin]; exact h.2.2⟩
    have h1 := Causal.Flat.lorentz.isFutureCausal_apply h (F.future' v hv)
    rw [F.extendLin_apply, F.isFutureCausal_apply_iff] at h1
    exact ⟨h1.1, by rw [hQ]; exact hv.2⟩
  · intro h
    refine ⟨fun v => ?_, fun v hv => ?_, by rw [F.det_extendLin]; exact h.2.2⟩
    · obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
      rw [F.extendLin_apply, F.minkQ_apply, F.minkQ_apply, Causal.Flat.lorentz.minkQ_apply h]
    · obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
      rw [F.isFutureCausal_apply_iff] at hv
      rw [F.extendLin_apply, F.isFutureCausal_apply_iff, Causal.Flat.lorentz.minkQ_apply h]
      have ha : IsFutureCausal a := ⟨hv.1, by nlinarith [hv.2, sq_nonneg ‖b‖]⟩
      exact ⟨(Causal.Flat.lorentz.isFutureCausal_apply h ha).1, hv.2⟩

/-- **`SO₀(1, k) → SO₀(1, k + m)`**: an isometry of the Lorentzian factor, extended by the identity of the
Euclidean factor. -/
def extend : lorentz k →* lorentz (k + m) where
  toFun B := ⟨F.extendLin B.1, F.extendLin_mem_iff.2 B.2⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun v => by
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    exact F.extendLin_apply 1 a b)
  map_mul' A B := Subtype.ext (LinearEquiv.ext fun v => by
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    show F.extendLin (A.1 * B.1) _ = F.extendLin A.1 (F.extendLin B.1 _)
    rw [F.extendLin_apply, F.extendLin_apply, F.extendLin_apply]; rfl)

theorem extend_apply (B : lorentz k) (v : 𝕄 k) (w : 𝔼 m) :
    (F.extend B).1 (F (v, w)) = F (B.1 v, w) := F.extendLin_apply B.1 v w

theorem extend_injective : Function.Injective F.extend := fun A B h =>
  Subtype.ext (LinearEquiv.ext fun v => by
    have := F.extend_apply A v 0
    rw [h, F.extend_apply] at this
    exact (congrArg Prod.fst (F.toEquiv.injective this)).symm)

/-- **An isometry which fixes every point of the Euclidean factor is the extension of one isometry of the
Lorentzian factor.** -/
theorem exists_extend_eq {A : lorentz (k + m)} (hA : A ∈ fixer F.euc) : ∃ B, F.extend B = A := by
  let T : 𝕄 k →ₗ[ℝ] 𝕄 k := LinearMap.fst ℝ _ _ ∘ₗ
    ((F.toEquiv.trans (A.1.trans F.toEquiv.symm) : (𝕄 k × 𝔼 m) ≃ₗ[ℝ] 𝕄 k × 𝔼 m) :
      (𝕄 k × 𝔼 m) →ₗ[ℝ] 𝕄 k × 𝔼 m) ∘ₗ LinearMap.inl ℝ _ _
  have hfix : ∀ w : 𝔼 m, A.1 (F (0, w)) = F (0, w) := fun w => hA _ (F.apply_mem_euc.2 rfl)
  have hT0 : ∀ v, A.1 (F (v, 0)) = F (T v, 0) := by
    intro v
    obtain ⟨⟨a, b⟩, hab⟩ := F.exists_apply_eq (A.1 (F (v, 0)))
    have hTv : T v = a := by
      show (F.toEquiv.symm (A.1 (F (v, 0)))).1 = a
      rw [← hab, LinearEquiv.symm_apply_apply]
    have hb : b = 0 := by
      have h1 := Causal.Flat.minkB_map_of_minkQ (A := (A.1 : 𝕄 (k + m) →ₗ[ℝ] 𝕄 (k + m)))
        (fun v => Causal.Flat.lorentz.minkQ_apply A.2 v) (F (v, 0)) (F (0, b))
      have h2 : 𝐁 (A.1 (F (v, 0))) (A.1 (F (0, b))) = 𝐁 (F (v, 0)) (F (0, b)) := h1
      rw [hfix, ← hab, F.minkB_apply, F.minkB_apply] at h2
      simp only [Causal.Flat.minkB_zero_right, zero_add, inner_zero_left] at h2
      exact inner_self_eq_zero.1 h2
    rw [← hab, hTv, hb]
  have hT : ∀ v w, A.1 (F (v, w)) = F (T v, w) := fun v w => by
    rw [F.apply_eq v w, map_add, hT0, hfix, ← F.apply_eq]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    have h := hT0 v
    rw [hv] at h
    have h0 : F ((0 : 𝕄 k), (0 : 𝔼 m)) = 0 := map_zero F.toEquiv
    rw [h0] at h
    exact congrArg Prod.fst (F.toEquiv.map_eq_zero_iff.1 (A.1.map_eq_zero_iff.1 h))
  have hext : F.extendLin (LinearEquiv.ofInjectiveEndo T hinj) = A.1 := LinearEquiv.ext fun v => by
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    rw [F.extendLin_apply, hT]; rfl
  exact ⟨⟨_, F.extendLin_mem_iff.1 (hext ▸ A.2)⟩, Subtype.ext hext⟩

/-- `B × id` fixes `L ⊕ ℝᵐ` iff `B` fixes `L`, pointwise. -/
theorem extend_mem_fixer_iff {L : Submodule ℝ (𝕄 k)} {B : lorentz k} :
    F.extend B ∈ fixer (F.leaf L) ↔ B ∈ fixer L := by
  constructor
  · intro h v hv
    have := h (F (v, 0)) (F.apply_mem_leaf.2 hv)
    rw [F.extend_apply] at this
    exact congrArg Prod.fst (F.toEquiv.injective this)
  · intro h v hv
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    rw [F.extend_apply, h a (F.apply_mem_leaf.1 hv)]

/-- **`Γ_L ≃ Γ_{L ⊕ ℝᵐ}`**: `B ↦ B × id`. The inverse is the restriction to the Lorentzian factor. -/
def fixerEquiv (L : Submodule ℝ (𝕄 k)) : fixer L ≃* fixer (F.leaf L) :=
  MulEquiv.ofBijective ((F.extend.comp (fixer L).subtype).codRestrict _
      fun B => F.extend_mem_fixer_iff.2 B.2)
    ⟨fun _ _ h => Subtype.ext (F.extend_injective (congrArg Subtype.val h)), fun A => by
      obtain ⟨B, hB⟩ := F.exists_extend_eq (A := A.1) fun v hv => A.2 v
        (Submodule.map_mono (Submodule.prod_mono bot_le le_rfl) hv)
      exact ⟨⟨B, F.extend_mem_fixer_iff.1 (by rw [hB]; exact A.2)⟩, Subtype.ext hB⟩⟩

/-- The isomorphism is `B ↦ B × id`, read in the frame. -/
theorem fixerEquiv_apply (L : Submodule ℝ (𝕄 k)) (B : fixer L) (v : 𝕄 k) (w : 𝔼 m) :
    (F.fixerEquiv L B).1.1 (F (v, w)) = F (B.1.1 v, w) := F.extend_apply B.1 v w

/-- **`ℝ^{1,k}/L ≃ ℝ^{1,k+m}/(L ⊕ ℝᵐ)`**, `[v] ↦ [F(v, 0)]`. -/
def quotEquiv (L : Submodule ℝ (𝕄 k)) : (𝕄 k ⧸ L) ≃ₗ[ℝ] 𝕄 (k + m) ⧸ F.leaf L :=
  LinearEquiv.ofBijective (L.mapQ (F.leaf L)
      ((F.toEquiv : (𝕄 k × 𝔼 m) →ₗ[ℝ] 𝕄 (k + m)) ∘ₗ LinearMap.inl ℝ _ _)
      fun _ hv => F.apply_mem_leaf.2 hv) (by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x => ?_
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        intro h
        exact (Submodule.Quotient.mk_eq_zero L).2
          (F.apply_mem_leaf.1 ((Submodule.Quotient.mk_eq_zero _).1 h))
    · intro x
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
        refine ⟨Submodule.Quotient.mk a, (Submodule.Quotient.eq _).2 ?_⟩
        show F (a, 0) - F (a, b) ∈ _
        rw [F.apply_eq a b, sub_add_cancel_left]
        exact (F.leaf L).neg_mem (F.apply_mem_leaf.2 L.zero_mem))

theorem quotEquiv_mk (L : Submodule ℝ (𝕄 k)) (v : 𝕄 k) :
    F.quotEquiv L (Submodule.Quotient.mk v) = Submodule.Quotient.mk (F (v, 0)) := rfl

/-- **The directions at `L ⊕ ℝᵐ` are those at `L`.** -/
def dirHomeo (L : Submodule ℝ (𝕄 k)) : Dir L ≃ₜ Dir (F.leaf L) := raySphereHomeomorph (F.quotEquiv L)

/-- It carries the ray of `[v]` to the ray of `[F(v, 0)]`. -/
theorem dirHomeo_spec (L : Submodule ℝ (𝕄 k)) {σ : Dir L} {v : 𝕄 k}
    (h : (σ : 𝕄 k ⧸ L) = Submodule.Quotient.mk v) :
    ∃ c : ℝ, 0 < c ∧ (F.dirHomeo L σ : 𝕄 (k + m) ⧸ F.leaf L) = c • Submodule.Quotient.mk (F (v, 0)) := by
  refine ⟨‖F.quotEquiv L σ‖⁻¹, inv_pos.2 (norm_pos_iff.2
    ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ))), ?_⟩
  rw [← F.quotEquiv_mk, ← h]; rfl

/-- **The two actions on the directions are the same.** -/
theorem dirHomeo_smul (L : Submodule ℝ (𝕄 k)) (B : fixer L) (σ : Dir L) :
    F.dirHomeo L (B • σ) = F.fixerEquiv L B • F.dirHomeo L σ := by
  rw [fixer_smul_def, fixer_smul_def]
  refine raySphereHomeomorph_linRaySmul _ (fun x => ?_) σ
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    rw [fixer.tangent_mk, F.quotEquiv_mk, F.quotEquiv_mk, fixer.tangent_mk, F.fixerEquiv_apply]

end Frame

/-! ## 5. Leaves of codimension two and space-like junctions of codimension three -/

/-- **The stabiliser of a leaf of codimension `2` and its action on the normal directions are those of a point of
`HS²`.** `P = F(ℝ p × ℝᵐ)`, `p` a ray of `ℝ^{1,2}`. Restriction to `W^⊥ = F(ℝ^{1,2} × 0)` is an isomorphism `e` from
`Γ_P` onto `Γ_p`, `F(v, w) ↦ [v]` induces a homeomorphism `h` from the rays of `V/P` onto the circle `ℓ(p)` of the rays
of `ℝ^{1,2}/ℝ p`, and `h (A σ) = e(A) h(σ)`. -/
theorem exists_link_of_line (F : Frame 2 m) (p : HS 2) :
    ∃ (e : fixer (F.leaf (ℝ ∙ (p : 𝕄 2))) ≃* GammaP p) (h : Dir (F.leaf (ℝ ∙ (p : 𝕄 2))) ≃ₜ Link p),
      (∀ A v w, A.1.1 (F (v, w)) = F ((e A).1.1 v, w)) ∧
      (∀ A σ, h (A • σ) = e A • h σ) ∧
      ∀ (σ : Dir (F.leaf (ℝ ∙ (p : 𝕄 2)))) v w, (σ : 𝕄 (2 + m) ⧸ F.leaf (ℝ ∙ (p : 𝕄 2))) =
          Submodule.Quotient.mk (F (v, w)) →
        ∃ c : ℝ, 0 < c ∧ (h σ : TpHS p) = c • (Submodule.Quotient.mk v : TpHS p) := by
  have key : ∀ A : fixer (ℝ ∙ (p : 𝕄 2)), A.1 ∈ GammaP p := fun A => by rw [← fixer_span]; exact A.2
  let e₁ : fixer (ℝ ∙ (p : 𝕄 2)) ≃* GammaP p := MulEquiv.subgroupCongr (fixer_span p)
  refine ⟨(F.fixerEquiv _).symm.trans e₁, (F.dirHomeo _).symm, fun A v w => ?_, fun A σ => ?_,
    fun σ v w hσ => ?_⟩
  · obtain ⟨B, rfl⟩ := (F.fixerEquiv _).surjective A
    rw [F.fixerEquiv_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl
  · obtain ⟨B, rfl⟩ := (F.fixerEquiv _).surjective A
    obtain ⟨τ, rfl⟩ := (F.dirHomeo _).surjective σ
    rw [← F.dirHomeo_smul, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl
  · obtain ⟨τ, rfl⟩ := (F.dirHomeo _).surjective σ
    rw [Homeomorph.symm_apply_apply]
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (τ : 𝕄 2 ⧸ (ℝ ∙ (p : 𝕄 2)))
    obtain ⟨c, hc, h1⟩ := F.dirHomeo_spec _ hu.symm
    have h2 : (Submodule.Quotient.mk (F (v, w)) : 𝕄 (2 + m) ⧸ F.leaf (ℝ ∙ (p : 𝕄 2))) =
        Submodule.Quotient.mk (F (v, 0)) := (Submodule.Quotient.eq _).2 (by
      rw [F.apply_eq v w, add_sub_cancel_left]; exact F.apply_mem_leaf.2 (Submodule.zero_mem _))
    have h3 : F.quotEquiv (ℝ ∙ (p : 𝕄 2)) (c • Submodule.Quotient.mk u) =
        F.quotEquiv (ℝ ∙ (p : 𝕄 2)) (Submodule.Quotient.mk v) := by
      rw [map_smul, F.quotEquiv_mk, F.quotEquiv_mk, ← h1, hσ, h2]
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    rw [show (Submodule.Quotient.mk v : TpHS p) = c • Submodule.Quotient.mk u from
      ((F.quotEquiv _).injective h3).symm, inv_smul_smul₀ hc.ne']
    exact hu.symm

/-- **(2)** The stabiliser and the directions of a subspace `P` of codimension `2` of `ℝ^{1,2+m}`, for every
positive definite `W ⊆ P` of dimension `m`. -/
theorem exists_link_of_codim_two {P W : Submodule ℝ (𝕄 (2 + m))} (hP : finrank ℝ P = m + 1)
    (hWP : W ≤ P) (hW : finrank ℝ W = m) (hpos : IsPosDef W) :
    ∃ (F : Frame 2 m) (p : HS 2), F.euc = W ∧ F.mink = minkOrth W ∧ F.leaf (ℝ ∙ (p : 𝕄 2)) = P ∧
      ∃ (e : fixer P ≃* GammaP p) (h : Dir P ≃ₜ Link p),
        (∀ A v w, A.1.1 (F (v, w)) = F ((e A).1.1 v, w)) ∧ (∀ A σ, h (A • σ) = e A • h σ) ∧
        ∀ (σ : Dir P) v w, (σ : 𝕄 (2 + m) ⧸ P) = Submodule.Quotient.mk (F (v, w)) →
          ∃ c : ℝ, 0 < c ∧ (h σ : TpHS p) = c • (Submodule.Quotient.mk v : TpHS p) := by
  obtain ⟨g, p, h1, h2, rfl⟩ := exists_frame_of_codim_two hP hWP hW hpos
  exact ⟨_, p, h1, h2, rfl, exists_link_of_line _ p⟩

/-- The pointwise stabiliser of the Euclidean factor of a frame is `SO₀(1, 2)`, and its directions are `HS²`. -/
theorem exists_link_of_euc (F : Frame 2 m) :
    ∃ (e : fixer (F.leaf ⊥) ≃* lorentz 2) (h : Dir (F.leaf ⊥) ≃ₜ HS 2),
      (∀ A v w, A.1.1 (F (v, w)) = F ((e A).1 v, w)) ∧ (∀ A σ, h (A • σ) = e A • h σ) ∧
      ∀ (σ : Dir (F.leaf ⊥)) v w, (σ : 𝕄 (2 + m) ⧸ F.leaf ⊥) = Submodule.Quotient.mk (F (v, w)) →
        ∃ c : ℝ, 0 < c ∧ (h σ : 𝕄 2) = c • v := by
  let e₁ : fixer (⊥ : Submodule ℝ (𝕄 2)) ≃* lorentz 2 :=
    (MulEquiv.subgroupCongr fixer_bot).trans Subgroup.topEquiv
  let q : (𝕄 2 ⧸ (⊥ : Submodule ℝ (𝕄 2))) ≃ₗ[ℝ] 𝕄 2 := Submodule.quotEquivOfEqBot ⊥ rfl
  have hq : ∀ v, q (Submodule.Quotient.mk v) = v := fun v => rfl
  let h₁ : Dir (⊥ : Submodule ℝ (𝕄 2)) ≃ₜ HS 2 := raySphereHomeomorph q
  have hh : ∀ (B : fixer (⊥ : Submodule ℝ (𝕄 2))) σ, h₁ (B • σ) = e₁ B • h₁ σ := fun B σ =>
    raySphereHomeomorph_linRaySmul q (fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H v => rfl) σ
  refine ⟨(F.fixerEquiv ⊥).symm.trans e₁, (F.dirHomeo ⊥).symm.trans h₁, fun A v w => ?_, fun A σ => ?_,
    fun σ v w hσ => ?_⟩
  · obtain ⟨B, rfl⟩ := (F.fixerEquiv ⊥).surjective A
    refine (F.fixerEquiv_apply ⊥ B v w).trans ?_
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl
  · obtain ⟨B, rfl⟩ := (F.fixerEquiv ⊥).surjective A
    obtain ⟨τ, rfl⟩ := (F.dirHomeo ⊥).surjective σ
    refine (congrArg _ (F.dirHomeo_smul ⊥ B τ).symm).trans ?_
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
      MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hh]
  · obtain ⟨τ, rfl⟩ := (F.dirHomeo ⊥).surjective σ
    rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (τ : 𝕄 2 ⧸ (⊥ : Submodule ℝ (𝕄 2)))
    obtain ⟨c, hc, h1⟩ := F.dirHomeo_spec ⊥ hu.symm
    have h2 : (Submodule.Quotient.mk (F (v, w)) : 𝕄 (2 + m) ⧸ F.leaf ⊥) =
        Submodule.Quotient.mk (F (v, 0)) := (Submodule.Quotient.eq _).2 (by
      rw [F.apply_eq v w, add_sub_cancel_left]; exact F.apply_mem_leaf.2 (Submodule.zero_mem _))
    have h3 : F.quotEquiv ⊥ (c • Submodule.Quotient.mk u) = F.quotEquiv ⊥ (Submodule.Quotient.mk v) := by
      rw [map_smul, F.quotEquiv_mk, F.quotEquiv_mk, ← h1]
      exact hσ.trans h2
    have h4 : c • u = v := by
      have := congrArg q ((F.quotEquiv ⊥).injective h3)
      rwa [map_smul, hq, hq] at this
    have hq0 : q τ ≠ 0 := (LinearEquiv.map_ne_zero_iff q).2 (raySphere_ne_zero τ)
    refine ⟨‖q τ‖⁻¹ * c⁻¹, mul_pos (inv_pos.2 (norm_pos_iff.2 hq0)) (inv_pos.2 hc), ?_⟩
    rw [← h4, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
    show ‖q τ‖⁻¹ • q τ = ‖q τ‖⁻¹ • u
    rw [← hu, hq]

/-- **(3) A positive definite subspace of codimension `3`**: it is the Euclidean factor of a frame, its pointwise
stabiliser is the whole `SO₀(1, 2)`, and its directions are `HS²`, with the same action: the link is the one of a
point of `ℝ^{1,2}`. -/
theorem exists_link_of_codim_three {W : Submodule ℝ (𝕄 (2 + m))} (hW : finrank ℝ W = m)
    (hpos : IsPosDef W) :
    ∃ F : Frame 2 m, F.euc = W ∧ F.mink = minkOrth W ∧
      ∃ (e : fixer W ≃* lorentz 2) (h : Dir W ≃ₜ HS 2),
        (∀ A v w, A.1.1 (F (v, w)) = F ((e A).1 v, w)) ∧ (∀ A σ, h (A • σ) = e A • h σ) ∧
        ∀ (σ : Dir W) v w, (σ : 𝕄 (2 + m) ⧸ W) = Submodule.Quotient.mk (F (v, w)) →
          ∃ c : ℝ, 0 < c ∧ (h σ : 𝕄 2) = c • v := by
  obtain ⟨g, hg⟩ := exists_frame le_rfl hW hpos
  refine ⟨(Frame.std 2 m).comp g, hg, by rw [← hg, Frame.minkOrth_euc], ?_⟩
  subst hg
  exact exists_link_of_euc _

/-- **A leaf does not see the orientation of `ℝ^{1,2}`.** When the Euclidean factor is not zero, each linear isometry
`T` of `ℝ^{1,k}` which preserves the future cone, of determinant `1` or `−1`, is the restriction to `F(ℝ^{1,k} × 0)` of
an element of `SO₀(1, k + m)` which preserves the Euclidean factor. So two links which are images of each other by
a reflection belong to isometric leaves as soon as `m ≥ 1`. -/
theorem Frame.exists_mirror (F : Frame k m) (hm : 1 ≤ m) {T : 𝕄 k ≃ₗ[ℝ] 𝕄 k} (hQ : ∀ v, 𝐐 (T v) = 𝐐 v)
    (hT : ∀ v, IsFutureCausal v → IsFutureCausal (T v)) :
    ∃ (A : lorentz (k + m)) (S : (𝔼 m) ≃ₗᵢ[ℝ] 𝔼 m), ∀ v w, A.1 (F (v, w)) = F (T v, S w) := by
  obtain ⟨S, hS⟩ : ∃ S : (𝔼 m) ≃ₗᵢ[ℝ] 𝔼 m, LinearMap.det (T : 𝕄 k →ₗ[ℝ] 𝕄 k) *
      LinearMap.det (S.toLinearEquiv : (𝔼 m) →ₗ[ℝ] 𝔼 m) = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((Causal.Flat.det_sq_of_minkQ
      (A := (T : 𝕄 k →ₗ[ℝ] 𝕄 k)) hQ).trans (one_pow 2).symm) with h | h
    · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_⟩
      rw [h, one_mul]; exact LinearMap.det_id
    · have hu : (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) ≠ 0 := fun h => by
        have := congrArg (fun x : 𝔼 m => x ⟨0, hm⟩) h
        simp at this
      exact ⟨(ℝ ∙ (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)))ᗮ.reflection, by
        rw [h, det_reflection_orthogonal_singleton hu]; norm_num⟩
  let A : 𝕄 (k + m) ≃ₗ[ℝ] 𝕄 (k + m) := F.toEquiv.symm.trans ((T.prodCongr S.toLinearEquiv).trans F.toEquiv)
  have hA : ∀ v w, A (F (v, w)) = F (T v, S w) := fun v w => by
    show F.toEquiv (T (F.toEquiv.symm (F.toEquiv (v, w))).1, S (F.toEquiv.symm (F.toEquiv (v, w))).2) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨⟨A, fun v => ?_, fun v hv => ?_, ?_⟩, S, hA⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    rw [hA, F.minkQ_apply, F.minkQ_apply, hQ, S.norm_map]
  · obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    rw [F.isFutureCausal_apply_iff] at hv
    rw [hA, F.isFutureCausal_apply_iff, hQ, S.norm_map]
    exact ⟨(hT a ⟨hv.1, by nlinarith [hv.2, sq_nonneg ‖b‖]⟩).1, hv.2⟩
  · have h := LinearMap.det_conj (LinearMap.prodMap (T : 𝕄 k →ₗ[ℝ] 𝕄 k)
      (S.toLinearEquiv : (𝔼 m) →ₗ[ℝ] 𝔼 m)) F.toEquiv
    rw [LinearMap.det_prodMap, hS] at h
    exact h

/-! ### The circles -/

/-- An atlas with values in `X`, read in `X'` by a homeomorphism `h` which carries the action of `G` to the one
of `G'`: one is a `(G, X)`-atlas iff the other is a `(G', X')`-atlas. -/
theorem isGXAtlas_image_transHomeomorph {G G' X X' M : Type*} [Group G] [Group G'] [TopologicalSpace X]
    [TopologicalSpace X'] [MulAction G X] [MulAction G' X'] [TopologicalSpace M] (e : G ≃* G')
    (h : X ≃ₜ X') (he : ∀ g x, h (g • x) = e g • h x) (A : Set (OpenPartialHomeomorph M X)) :
    IsGXAtlas G' ((fun φ => φ.transHomeomorph h) '' A) ↔ IsGXAtlas G A := by
  constructor
  · intro H φ hφ φ' hφ' x hx
    obtain ⟨g, hg⟩ := H _ ⟨φ, hφ, rfl⟩ _ ⟨φ', hφ', rfl⟩ x hx
    refine ⟨e.symm g, fun y hy => h.injective ?_⟩
    rw [he, e.apply_symm_apply]
    exact hg y hy
  · rintro H _ ⟨φ, hφ, rfl⟩ _ ⟨φ', hφ', rfl⟩ x hx
    obtain ⟨g, hg⟩ := H φ hφ φ' hφ' x hx
    refine ⟨e g, fun y hy => ?_⟩
    show h (φ' y) = e g • h (φ y)
    rw [hg y hy, he]

section Circles

variable {P : Submodule ℝ (𝕄 d)} {p : HS 2} (e : fixer P ≃* GammaP p) (h : Dir P ≃ₜ Link p)
  (he : ∀ A σ, h (A • σ) = e A • h σ) {C : Type*} [TopologicalSpace C]

include he in
/-- **The `(Γ_P, S(V/P))`-circles are the `(Γ_p, ℓ(p))`-circles**: a set of charts of `C` with values in the
directions at `P` is a `(Γ_P, S(V/P))`-atlas iff, read by `h`, it is a `(Γ_p, ℓ(p))`-atlas. -/
theorem isGXAtlas_leaf_iff (A : Set (OpenPartialHomeomorph C (Dir P))) :
    IsGXAtlas (GammaP p) ((fun φ => φ.transHomeomorph h) '' A) ↔ IsGXAtlas (fixer P) A :=
  isGXAtlas_image_transHomeomorph e h he A

/-- **The link circle of a leaf, as a circle of the library**: a `(Γ_P, S(V/P))`-structure on a circle `C`, its
charts followed by `h`, is a `(Γ_p, ℓ(p))`-circle; so it has the types of `GX.GammaLinkCircle`. -/
def leafCircle [ChartedSpace (Dir P) C] [HasGroupoid C (gxGroupoid (fixer P) (Dir P))]
    (hC : IsCircle C) : GammaLinkCircle C where
  pt := p
  atlas :=
    { atlas := (fun φ => φ.transHomeomorph h) '' atlas (Dir P) C
      chartAt := fun x => (chartAt (Dir P) x).transHomeomorph h
      mem_chart_source := fun x => mem_chart_source (Dir P) x
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas (Dir P) x, rfl⟩ }
  hasGroupoid := by
    refine @HasGroupoid.mk (Link p) _ C _ (_) _ ?_
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid
      (HasGroupoid.compatible (G := gxGroupoid (fixer P) (Dir P)) hφ hφ') hx.1 hx.2
    refine ⟨e g, hg.mono fun y hy => ?_⟩
    show h (φ' y) = e g • h (φ y)
    rw [hy, he]
  isCircle := hC

end Circles

/-! ## 6. The affine isometries -/

namespace Frame

variable (F : Frame k m)

/-- The affine map `F ∘ (g × id) ∘ F⁻¹`. -/
def affineExtend (g : 𝕄 k ≃ᵃ[ℝ] 𝕄 k) : 𝕄 (k + m) ≃ᵃ[ℝ] 𝕄 (k + m) :=
  F.toEquiv.symm.toAffineEquiv.trans
    ((g.prodCongr (AffineEquiv.refl ℝ (𝔼 m))).trans F.toEquiv.toAffineEquiv)

theorem affineExtend_apply (g : 𝕄 k ≃ᵃ[ℝ] 𝕄 k) (v : 𝕄 k) (w : 𝔼 m) :
    F.affineExtend g (F (v, w)) = F (g v, w) := by
  show F.toEquiv (g (F.toEquiv.symm (F.toEquiv (v, w))).1, (F.toEquiv.symm (F.toEquiv (v, w))).2) = _
  rw [LinearEquiv.symm_apply_apply]

/-- **`Isom₀(ℝ^{1,k}) → Isom₀(ℝ^{1,k+m})`**, `g ↦ g × id` read in the frame. -/
def isomExtend : Causal.Flat.isom k →* Causal.Flat.isom (k + m) where
  toFun g := ⟨F.affineExtend g.1, by
    rw [Causal.Flat.mem_isom_iff]
    exact F.extendLin_mem_iff.2 (Causal.Flat.mem_isom_iff.1 g.2)⟩
  map_one' := Subtype.ext (AffineEquiv.ext fun v => by
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    exact F.affineExtend_apply 1 a b)
  map_mul' A B := Subtype.ext (AffineEquiv.ext fun v => by
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    show F.affineExtend (A.1 * B.1) _ = F.affineExtend A.1 (F.affineExtend B.1 _)
    rw [F.affineExtend_apply, F.affineExtend_apply, F.affineExtend_apply]; rfl)

theorem isomExtend_smul (g : Causal.Flat.isom k) (v : 𝕄 k) (w : 𝔼 m) :
    F.isomExtend g • F (v, w) = F (g • v, w) := F.affineExtend_apply g.1 v w

set_option synthInstance.maxHeartbeats 100000 in
/-- A frame is a homeomorphism. -/
def homeo : (𝕄 k × 𝔼 m) ≃ₜ 𝕄 (k + m) := F.toEquiv.toContinuousLinearEquiv.toHomeomorph

theorem homeo_apply (x : 𝕄 k × 𝔼 m) : F.homeo x = F x := rfl

end Frame

end GX.Leaf
