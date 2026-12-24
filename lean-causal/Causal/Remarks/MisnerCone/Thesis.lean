import Causal.Remarks.MisnerCone.Gluing

/-!
# The construction of the thesis, for every half-plane and every hyperbolic isometry

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

> Soit $\Pi$ un demi-plan de type $(1,1)$ plongé dans $\mass{}$ dont le bord $\Delta$ est de type
> espace et soit $\gamma$ une isométrie hyperbolique fixant $\Delta$ point par point. On considère le
> polytope donné par l'enveloppe convexe de $\Pi$ et $\gamma \Pi$. Les deux 2-cellules du polytope
> $P$ sont exactement les demi-plans $\Pi$ et $\gamma \Pi$. Le collage de $P$ sur lui-même en
> identifiant ses deux 2-cellules via $\gamma$ est une $\mass{}$-variété singulière de lieu singulier
> $\Delta$ qui n'est pas une $\mass{\geq 0}$-variété.
> (`papers/gx/sources/thesis/these.tex:4571–4576`)

`halfPlane`, `edge`, `polytope`, `glueRel`, `Glued` transcribe the data and the gluing.
`exists_presents`: a boost of rapidity `β > 0` and an isometry of Minkowski space present every
such `(Π, γ)`, up to the sign `ε` which says on which side in time of its edge `Π` lies.
`Presents.polytope_eq`: `P` is closed with frontier `Π ∪ γΠ`. `Presents.exists_homeomorph`: `P/∼`
is the Misner cone. `halfPlane_of_type_one_one`: a half-plane of type `(1,1)` with a spacelike
edge is one with a timelike direction.

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace Complex
open scoped Real Pointwise

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis Polar polar_arg nullToMink
  nullToMinkHomeomorph)

/-! ### The data of the thesis -/

/-- The half-plane through the line `p₀ + ℝ v`, on the side of `u`. -/
def halfPlane (p₀ v u : Minkowski 2) : Set (Minkowski 2) :=
  {m | ∃ s r : ℝ, 0 ≤ r ∧ m = p₀ + s • v + r • u}

/-- The edge `p₀ + ℝ v` of the half-plane. -/
def edge (p₀ v : Minkowski 2) : Set (Minkowski 2) := {m | ∃ s : ℝ, m = p₀ + s • v}

/-- The polytope: the convex hull of `Π` and `γΠ`. -/
def polytope (F : Set (Minkowski 2)) (γ : Flat.isom 2) : Set (Minkowski 2) :=
  convexHull ℝ (F ∪ (fun m => γ • m) '' F)

/-- The identification of the two faces via `γ`: `x ∈ γΠ` is identified with `y ∈ Π` if `x = γ y`.
-/
def glueRel (F : Set (Minkowski 2)) (γ : Flat.isom 2) (x y : polytope F γ) : Prop :=
  (y : Minkowski 2) ∈ F ∧ (x : Minkowski 2) = γ • (y : Minkowski 2)

/-- **The gluing of the polytope on itself**, with its quotient topology. -/
abbrev Glued (F : Set (Minkowski 2)) (γ : Flat.isom 2) : Type := Quot (glueRel F γ)

/-- **A half-plane of type `(1,1)` with a spacelike edge**: if the plane directed by `v`
(spacelike) and `w` has signature `(1,1)`, its half-plane on the side of `w` is the one on the
side of a timelike `u`. -/
theorem halfPlane_of_type_one_one {p₀ v w : Minkowski 2} (hv : 0 < Flat.minkQ v)
    (hw : Flat.minkQ w * Flat.minkQ v - Flat.minkB w v ^ 2 < 0) :
    ∃ u : Minkowski 2, Flat.minkQ u < 0 ∧ halfPlane p₀ v w = halfPlane p₀ v u := by
  set k := Flat.minkB w v / Flat.minkQ v with hk
  have hkv : k * Flat.minkQ v = Flat.minkB w v := by rw [hk]; field_simp
  have hQ : Flat.minkQ (w - k • v) * Flat.minkQ v =
      Flat.minkQ w * Flat.minkQ v - Flat.minkB w v ^ 2 := by
    have h1 : Flat.minkQ (w - k • v) = Flat.minkQ w - 2 * k * Flat.minkB w v +
        k ^ 2 * Flat.minkQ v := by
      rw [minkQ_coord, minkQ_coord, minkQ_coord, minkB_coord]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    linear_combination (k * Flat.minkQ v - Flat.minkB w v) * hkv
  refine ⟨w - k • v, ?_, ?_⟩
  · by_contra h
    nlinarith [mul_nonneg (not_lt.1 h) hv.le]
  · ext m
    constructor
    · rintro ⟨s, r, hr, rfl⟩; exact ⟨s + r * k, r, hr, by module⟩
    · rintro ⟨s, r, hr, rfl⟩; exact ⟨s - r * k, r, hr, by module⟩

/-! ### The normal form -/

/-- `R ↦ g (ε · nullToMink R)`, for an isometry `g` and `ε ≠ 0` (`ε = ± 1` below), as an affine
equivalence. -/
noncomputable def frameAff (g : Flat.isom 2) (ε : ℝˣ) : (ℝ × ℝ × ℝ) ≃ᵃ[ℝ] Minkowski 2 :=
  (nullToMink.trans (LinearEquiv.smulOfUnit ε)).toAffineEquiv.trans g.1

/-- The same map as a homeomorphism. -/
noncomputable def frame (g : Flat.isom 2) (ε : ℝˣ) : (ℝ × ℝ × ℝ) ≃ₜ Minkowski 2 :=
  (frameAff g ε).toHomeomorphOfFiniteDimensional

theorem frame_apply (g : Flat.isom 2) (ε : ℝˣ) (R : ℝ × ℝ × ℝ) :
    frame g ε R = g • ((ε : ℝ) • nullToMink R) := rfl

theorem frame_symm_eq {g : Flat.isom 2} {ε : ℝˣ} {R : ℝ × ℝ × ℝ} {m : Minkowski 2}
    (h : m = frame g ε R) : (frame g ε).symm m = R := by rw [h, Homeomorph.symm_apply_apply]

theorem image_convexHull_frame (g : Flat.isom 2) (ε : ℝˣ) (S : Set (ℝ × ℝ × ℝ)) :
    frame g ε '' convexHull ℝ S = convexHull ℝ (frame g ε '' S) :=
  (frameAff g ε).toAffineMap.image_convexHull S

theorem nullBoost_nullBoost (s t : ℝ) (R : ℝ × ℝ × ℝ) :
    nullBoost s (nullBoost t R) = nullBoost (s + t) R := by
  simp only [nullBoost]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only; rw [Real.exp_add]; ring
  · simp only; rw [neg_add, Real.exp_add]; ring

theorem nullBoost_zero (R : ℝ × ℝ × ℝ) : nullBoost 0 R = R := by simp [nullBoost]

/-- The presentation of the data `(Π, γ)` by the wedge of rapidity `β`: through the frame, `Π` is
one of the two faces of the wedge and `γ` the boost towards the other. -/
def Presents (g : Flat.isom 2) (ε : ℝˣ) (β : ℝ) (F D : Set (Minkowski 2)) (γ : Flat.isom 2) :
    Prop :=
  D = frame g ε '' {R | R.1 = 0 ∧ R.2.1 = 0} ∧
  ((F = frame g ε '' face ∧ ∀ R, γ • frame g ε R = frame g ε (nullBoost β R)) ∨
    (F = frame g ε '' (nullBoost β '' face) ∧
      ∀ R, γ • frame g ε R = frame g ε (nullBoost (-β) R)))

/-- **Normal form.** Every timelike half-plane `Π` with a spacelike edge `Δ`, with an isometry
`γ ≠ id` of `SO₀(1,2) ⋉ ℝ³` fixing `Δ` pointwise, is presented by a wedge; `ε = 1` if `Π` is in the
future of its edge, `ε = -1` if it is in the past. -/
theorem exists_presents {p₀ v u : Minkowski 2} (hv : 0 < Flat.minkQ v) (hu : Flat.minkQ u < 0)
    {γ : Flat.isom 2} (hγ : ∀ m ∈ edge p₀ v, γ • m = m) (hγ1 : γ ≠ 1) :
    ∃ (g : Flat.isom 2) (ε : ℝˣ) (β : ℝ), 0 < β ∧ ((ε = 1 ∧ 0 < u.1) ∨ (ε = -1 ∧ u.1 < 0)) ∧
      Presents g ε β (halfPlane p₀ v u) (edge p₀ v) γ := by
  -- the component of `u` orthogonal to the edge
  set k := Flat.minkB u v / Flat.minkQ v with hk
  set u' := u - k • v with hu'
  have huu' : u = u' + k • v := by rw [hu']; abel
  have hu'v : Flat.minkB u' v = 0 := by
    have hkv : k * Flat.minkQ v = Flat.minkB u v := by rw [hk]; field_simp
    rw [minkQ_coord, minkB_coord] at hkv
    rw [minkB_coord, hu']
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination -hkv
  have hQ' : Flat.minkQ u = Flat.minkQ u' + k ^ 2 * Flat.minkQ v := by
    have h := hu'v
    rw [minkB_coord] at h
    conv_lhs => rw [huu']
    rw [minkQ_coord, minkQ_coord, minkQ_coord]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination 2 * k * h
  have hu'Q : Flat.minkQ u' < 0 := by nlinarith [mul_nonneg (sq_nonneg k) hv.le]
  -- `u` and `u'` have the same time orientation
  have hsame : 0 < u.1 * u'.1 := by
    have h1 : Flat.minkB u u' = Flat.minkQ u' := by
      have h := hu'v
      rw [minkB_coord] at h
      conv_lhs => rw [huu']
      rw [minkB_coord, minkQ_coord]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      linear_combination k * h
    rw [← h1] at hu'Q
    have h2 := hu'Q
    rw [h1, minkQ_coord] at h2
    rw [minkB_coord] at hu'Q
    rw [minkQ_coord] at hu
    have hCS : (u.2 0 * u'.2 0 + u.2 1 * u'.2 1) ^ 2 ≤
        (u.2 0 ^ 2 + u.2 1 ^ 2) * (u'.2 0 ^ 2 + u'.2 1 ^ 2) := by
      nlinarith [sq_nonneg (u.2 0 * u'.2 1 - u.2 1 * u'.2 0)]
    have hlt : (u.2 0 ^ 2 + u.2 1 ^ 2) * (u'.2 0 ^ 2 + u'.2 1 ^ 2) < u.1 ^ 2 * u'.1 ^ 2 :=
      mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
    by_contra hc
    nlinarith [not_lt.1 hc]
  -- the unit vectors
  set c := Real.sqrt (-Flat.minkQ u') with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hc2 : c ^ 2 = -Flat.minkQ u' := Real.sq_sqrt (by linarith)
  set d := Real.sqrt (Flat.minkQ v) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hv
  have hd2 : d ^ 2 = Flat.minkQ v := Real.sq_sqrt hv.le
  obtain ⟨ε, hε, hεu⟩ : ∃ ε : ℝˣ, ((ε = 1 ∧ 0 < u.1) ∨ (ε = -1 ∧ u.1 < 0)) ∧ 0 < ε * u'.1 := by
    rcases lt_or_ge 0 u.1 with h | h
    · exact ⟨1, Or.inl ⟨rfl, h⟩, by simpa using (pos_iff_pos_of_mul_pos hsame).1 h⟩
    · have h' : u.1 < 0 := lt_of_le_of_ne h fun h0 => by rw [h0, zero_mul] at hsame; exact
        hsame.false
      have h2 : u'.1 < 0 := (neg_iff_neg_of_mul_pos hsame).1 h'
      exact ⟨-1, Or.inr ⟨rfl, h'⟩, by simpa using h2⟩
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  obtain ⟨A, hA, hA0, hA2⟩ := exists_lorentz_frame (u := ((ε : ℝ) * c⁻¹) • u') (v := d⁻¹ • v)
    (by
      rw [Flat.minkQ_smul, mul_pow, sq (ε : ℝ), hεε, one_mul, inv_pow, hc2]
      field_simp
      rw [div_self hu'Q.ne])
    (by
      show 0 < (ε : ℝ) * c⁻¹ * u'.1
      rw [mul_right_comm]; positivity)
    (by rw [Flat.minkQ_smul, inv_pow, hd2]; field_simp)
    (by
      have h := hu'v
      rw [minkB_coord] at h ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
      linear_combination (ε : ℝ) * c⁻¹ * d⁻¹ * h)
  -- the frame
  let g : Flat.isom 2 := ⟨A.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Minkowski 2) p₀), by
    rw [Flat.mem_isom_iff]; exact hA⟩
  have hg : ∀ m, g • m = p₀ + A m := fun m => rfl
  have hdec : ∀ m : Minkowski 2, m = m.1 • vec 1 0 0 + m.2 0 • vec 0 1 0 + m.2 1 • vec 0 0 1 :=
    fun m => mink_ext (by simp) (by simp) (by simp)
  have hframe : ∀ r y : ℝ, frame g ε (r, r, y) = p₀ + (r * c⁻¹) • u' + ((ε : ℝ) * y * d⁻¹) • v :=
      by
    intro r y
    rw [frame_apply, hg, map_smul, nullToMink_eq_vec]
    have h1 : vec ((r + r) / 2) ((r - r) / 2) y = r • vec 1 0 0 + y • vec 0 0 1 :=
      mink_ext (by simp) (by simp) (by simp)
    simp only
    rw [h1, map_add, map_smul, map_smul, hA0, hA2, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul, ← add_assoc]
    congr 2
    congr 1
    linear_combination r * c⁻¹ * hεε
  have hedge : edge p₀ v = frame g ε '' {R | R.1 = 0 ∧ R.2.1 = 0} := by
    ext m
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨(0, 0, ε * s * d), ⟨rfl, rfl⟩, ?_⟩
      rw [hframe, zero_mul, zero_smul, add_zero]
      congr 2
      rw [← mul_assoc, ← mul_assoc, hεε, one_mul, mul_assoc, mul_inv_cancel₀ hd0.ne', mul_one]
    · rintro ⟨⟨a, b, y⟩, ⟨h1, h2⟩, rfl⟩
      simp only at h1 h2
      subst h1 h2
      exact ⟨_, by rw [hframe, zero_mul, zero_smul, add_zero]⟩
  have hhalf : halfPlane p₀ v u = frame g ε '' face := by
    ext m
    constructor
    · rintro ⟨s, r, hr, rfl⟩
      refine ⟨(r * c, r * c, ε * (s + r * k) * d), ⟨rfl, by positivity⟩, ?_⟩
      rw [hframe, mul_assoc r, mul_inv_cancel₀ hc0.ne', mul_one, ← mul_assoc, ← mul_assoc, hεε,
        one_mul, mul_assoc _ d, mul_inv_cancel₀ hd0.ne', mul_one]
      conv_rhs => rw [huu']
      module
    · rintro ⟨⟨a, b, y⟩, ⟨h1, h2⟩, rfl⟩
      simp only at h1 h2
      subst h1
      refine ⟨(ε : ℝ) * y * d⁻¹ - a * c⁻¹ * k, a * c⁻¹, by positivity, ?_⟩
      rw [hframe]
      conv_rhs => rw [huu']
      module
  -- the isometry `γ` in the frame
  have hfix : ∀ s : ℝ, γ • (p₀ + s • v) = p₀ + s • v := fun s => hγ _ ⟨s, rfl⟩
  set L := (γ : Minkowski 2 ≃ᵃ[ℝ] Minkowski 2).linear with hL
  have hγL : ∀ w, γ • (p₀ + w) = p₀ + L w := fun w => by
    have h := Flat.isom_smul_add γ p₀ w
    have h0 := hfix 0
    rw [zero_smul, add_zero] at h0
    rw [h, h0]
  have hLv : L v = v := by
    have h := hfix 1
    rw [one_smul, hγL] at h
    exact add_left_cancel h
  set B : Minkowski 2 ≃ₗ[ℝ] Minkowski 2 := A.trans (L.trans A.symm) with hB
  have hBm : B ∈ Flat.lorentz 2 := (Flat.lorentz 2).mul_mem
    ((Flat.lorentz 2).mul_mem ((Flat.lorentz 2).inv_mem hA) γ.2) hA
  have hAB : ∀ w, A (B w) = L (A w) := fun w => A.apply_symm_apply _
  have hB2 : B (vec 0 0 1) = vec 0 0 1 := by
    apply A.injective
    rw [hAB, hA2, map_smul, hLv]
  obtain ⟨s, hs⟩ := exists_eq_axisBoost hBm hB2
  have hγΦ : ∀ R, γ • frame g ε R = frame g ε (nullBoost s R) := fun R => by
    have h1 : B (nullToMink R) = nullToMink (nullBoost s R) := by
      rw [hs]; exact boost_smul_nullToMink s R
    rw [frame_apply, frame_apply, hg, hg, hγL, map_smul, map_smul, map_smul, ← hAB, h1]
  have hs0 : s ≠ 0 := by
    rintro rfl
    refine hγ1 (Subtype.ext (AffineEquiv.ext fun m => ?_))
    show γ • m = m
    obtain ⟨R, rfl⟩ := (frame g ε).surjective m
    rw [hγΦ, nullBoost_zero]
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · -- the wedge is swept backwards: exchange the faces
    have hg' : ∀ R, frame (g * boost s) ε R = frame g ε (nullBoost s R) := fun R => by
      rw [frame_apply, frame_apply, mul_smul]
      congr 1
      show Flat.axisBoost (d := 1) s ((ε : ℝ) • nullToMink R) = _
      rw [map_smul]
      congr 1
      exact boost_smul_nullToMink s R
    refine ⟨g * boost s, ε, -s, by linarith, hε, ?_, Or.inr ⟨?_, fun R => ?_⟩⟩
    · rw [hedge]
      ext m
      constructor
      · rintro ⟨R, ⟨h1, h2⟩, rfl⟩
        refine ⟨R, ⟨h1, h2⟩, ?_⟩
        rw [hg']
        congr 1
        exact Prod.ext (by simp [nullBoost, h1]) (Prod.ext (by simp [nullBoost, h2]) rfl)
      · rintro ⟨R, ⟨h1, h2⟩, rfl⟩
        refine ⟨R, ⟨h1, h2⟩, ?_⟩
        rw [hg']
        congr 1
        exact Prod.ext (by simp [nullBoost, h1]) (Prod.ext (by simp [nullBoost, h2]) rfl)
    · rw [hhalf, image_image]
      refine image_congr fun R _ => ?_
      rw [hg', nullBoost_nullBoost, add_neg_cancel, nullBoost_zero]
    · rw [hg', hγΦ, neg_neg, hg']
  · exact ⟨g, ε, s, hpos, hε, hedge, Or.inl ⟨hhalf, hγΦ⟩⟩

/-! ### The quotient is the Misner cone -/

section Quotient

variable {F D : Set (Minkowski 2)} {γ g : Flat.isom 2} {ε : ℝˣ} {β : ℝ}

/-- The polytope is the image of the wedge, and its frontier is the union of its two faces
(these.tex:4574: « les deux 2-cellules du polytope `P` sont exactement `Π` et `γΠ` »). -/
theorem Presents.polytope_eq [Fact (0 < β)] (h : Presents g ε β F D γ) :
    F ∪ (fun m => γ • m) '' F = frame g ε '' (face ∪ nullBoost β '' face) ∧
      polytope F γ = frame g ε '' wedge β ∧ IsClosed (polytope F γ) ∧
      frontier (polytope F γ) = F ∪ (fun m => γ • m) '' F := by
  have h1 : F ∪ (fun m => γ • m) '' F = frame g ε '' (face ∪ nullBoost β '' face) := by
    rw [image_union]
    rcases h.2 with ⟨rfl, hγ⟩ | ⟨rfl, hγ⟩
    · congr 1
      rw [image_image, image_image]
      exact image_congr fun R _ => hγ R
    · rw [union_comm]
      congr 1
      rw [image_image, image_image]
      refine image_congr fun R _ => ?_
      rw [hγ, nullBoost_nullBoost, neg_add_cancel, nullBoost_zero]
  have h2 : polytope F γ = frame g ε '' wedge β := by
    rw [polytope, h1, ← image_convexHull_frame, convexHull_faces]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2]; exact (frame g ε).isClosedMap _ isClosed_wedge
  · rw [h2, ← (frame g ε).image_frontier, frontier_wedge, h1]

/-- The identification of the two faces, read in the wedge. -/
theorem Presents.glueRel_iff (h : Presents g ε β F D γ) :
    (∀ p q : polytope F γ, glueRel F γ p q ↔ (frame g ε).symm p ∈ face ∧
      (frame g ε).symm q = nullBoost β ((frame g ε).symm p)) ∨
    (∀ p q : polytope F γ, glueRel F γ p q ↔ (frame g ε).symm q ∈ face ∧
      (frame g ε).symm p = nullBoost β ((frame g ε).symm q)) := by
  rcases h.2 with ⟨hF, hγ⟩ | ⟨hF, hγ⟩
  · refine Or.inr fun p q => ⟨?_, ?_⟩
    · rintro ⟨hq, hpq⟩
      obtain ⟨R, hR, hRq⟩ := hF.subset hq
      rw [← hRq, hγ] at hpq
      rw [frame_symm_eq hRq.symm, frame_symm_eq hpq]
      exact ⟨hR, rfl⟩
    · rintro ⟨hq, hpq⟩
      have hq' : frame g ε ((frame g ε).symm q) = q := (frame g ε).apply_symm_apply _
      refine ⟨hF.symm.subset ⟨_, hq, hq'⟩, ?_⟩
      rw [← hq', hγ, ← hpq, (frame g ε).apply_symm_apply]
  · refine Or.inl fun p q => ⟨?_, ?_⟩
    · rintro ⟨hq, hpq⟩
      obtain ⟨_, ⟨R, hR, rfl⟩, hRq⟩ := hF.subset hq
      rw [← hRq, hγ, nullBoost_nullBoost, neg_add_cancel, nullBoost_zero] at hpq
      rw [frame_symm_eq hRq.symm, frame_symm_eq hpq]
      exact ⟨hR, rfl⟩
    · rintro ⟨hp, hpq⟩
      have hp' : frame g ε ((frame g ε).symm p) = p := (frame g ε).apply_symm_apply _
      have hq' : frame g ε ((frame g ε).symm q) = q := (frame g ε).apply_symm_apply _
      refine ⟨hF.symm.subset ⟨_, ⟨_, hp, rfl⟩, by rw [← hpq, hq']⟩, ?_⟩
      rw [← hq', hpq, hγ, nullBoost_nullBoost, neg_add_cancel, nullBoost_zero, hp']

theorem Presents.symm_mem [Fact (0 < β)] (h : Presents g ε β F D γ) (p : polytope F γ) :
    (frame g ε).symm p ∈ wedge β := by
  have hp : (p : Minkowski 2) ∈ frame g ε '' wedge β := by rw [← h.polytope_eq.2.1]; exact p.2
  obtain ⟨R, hR, hRp⟩ := hp
  rw [← hRp, (frame g ε).symm_apply_apply]; exact hR

/-- **The glued polytope is the Misner cone**: a homeomorphism `h` such that a point `p` of the
polytope is `g (ε · D_θ(h[p]))` for the developing map `D` and an angle `θ ∈ [0, 2π]` of `h[p]`;
the edge goes onto the line. -/
theorem Presents.exists_homeomorph [Fact (0 < β)] (h : Presents g ε β F D γ) :
    ∃ φ : Glued F γ ≃ₜ MisnerCone β,
      (∀ p : polytope F γ, φ (Quot.mk _ p) = unlift β ((frame g ε).symm p)) ∧
      (∀ p : polytope F γ, ∃ θ ∈ Icc 0 (2 * π), Polar (φ (Quot.mk _ p)) θ ∧
        (p : Minkowski 2) = g • ((ε : ℝ) • nullToMink (lift β (φ (Quot.mk _ p)) θ))) ∧
      (∀ p : polytope F γ, (p : Minkowski 2) ∈ D ↔ φ (Quot.mk _ p) ∈ axis) ∧
      IsClosedMap (Quot.mk (glueRel F γ)) := by
  obtain ⟨-, hP, -, -⟩ := h.polytope_eq
  obtain ⟨⟨φ, hφ⟩, hcl⟩ := exists_homeomorph_of_wedge (β := β) (frame g ε) hP.symm h.glueRel_iff
  have hmem := h.symm_mem
  refine ⟨φ, hφ, fun p => ⟨_, wAngle_mem (hmem p), ?_, ?_⟩, fun p => ?_, hcl⟩
  · rw [hφ]; exact polar_wAngle _
  · rw [hφ, lift_wAngle (hmem p), ← frame_apply, (frame g ε).apply_symm_apply]
  · rw [hφ, h.1]
    have hadm := adm_of_wedge (hmem p)
    constructor
    · rintro ⟨R, ⟨h1, h2⟩, hRp⟩
      rw [frame_symm_eq hRp.symm, ← rad_eq_zero, rad_unlift, h1, zero_mul, Real.sqrt_zero]
    · intro hax
      refine ⟨_, ?_, (frame g ε).apply_symm_apply _⟩
      rcases hadm with hadm | hadm
      · rw [← rad_eq_zero, rad_unlift] at hax
        exact absurd hax (Real.sqrt_pos.2 (mul_pos hadm.1 hadm.2)).ne'
      · exact hadm

end Quotient

end Misner

end Causal
