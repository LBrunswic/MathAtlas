import GX.BBS.LineCylinderChart
import GX.Lorentz.SphericalCone

/-!
# BBS § 6, the static chart of a time-like line at `κ = −1`, its topological half: `lineCylHomeo⁻¹` followed by the static coordinates `(t, σ, φ mod α)` is a homeomorphism from a ball about the vertex of `e(𝔢(L))` onto an open neighbourhood of `(0, apex)` in `ℝ × H_α`, `α` the cone angle

Target `T-bbs-s6-line-static-homeo` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label`, so nothing is marked; route `papers/bbs/NOTES-3+1.md` N38 § 5, N37 § 5, N36 § 5;
DEC-213, DEC-214). Imports the strict `GX.BBS.LineCylinderChart` and `GX.Lorentz.SphericalCone`
only. No causal statement.

> The homeomorphism from `Susp.ball ε` onto an open neighbourhood of `(0, apex)` in `ℝ × H_α` is
> `lineCylHomeo⁻¹` followed by `(t, σ, φ mod α)`.
> - Line points go to `ℝ × {apex}`, with `t = θ`.
> - Regular points go off the apex.
> - Its first question is the period. For the angle data `A`, `ψ φ′ − ψ φ ∈ ℤ` exactly when
>   `φ′ − φ ∈ α ℤ`, with `α` the cone angle of record, `C.coneAngle` or its relation to the
>   period stated. (N38 § 5)
>
> Static coordinates about the line are `u = cosh ρ_s cos t`, `T = cosh ρ_s sin t`,
> `ρ = sinh ρ_s`. […] With `σ = arctan ρ`, the conformal static coordinates of N36 § 5 are
> `(t, σ, φ)`, `t = arcsin(T / √(1 + ρ²))`, on `|t| < π/2`. (N38 § 5)

## Main declarations

In the model `e(𝔢(L))` of a time-like `(Γ_p, ℓ(p))`-circle `C`, with angle data
`A : Δ.PushAngle` (`A.pt (T, ρ, φ)` the point over the graph-cylinder coordinates), `α = C.coneAngle`:

* **The period** — `GX.GammaLinkCircle.DevData.PushAngle.ψ_add_int_iff`:
  `(∃ n : ℤ, ψ φ' = ψ φ + n) ↔ ∃ m : ℤ, φ' = φ + m · C.coneAngle`, for **every** angle data, with
  the cone angle of record `GX.GammaLinkCircle.coneAngle` (`= |c|`, `c` the constant of
  `GX.GammaLinkCircle.DevData.exists_angle`). `…exists_sign_ψ`: `ψ (φ + m α) = ψ φ + m ε`,
  `ε = ±1` the orientation of `A`; `…ψ_injective` (`PushAngle` does not ask it: it follows).
  `nonempty_pushAngle` builds `ψ` with `ψ (φ + |c|) = ψ φ + 1`, the case `ε = 1`.
* **Descent to `ℝ/αℤ`** — `…pt_eq_of_coe_eq`: for `ρ ≥ 0` the point over `(T, ρ, φ)` depends on
  `φ` only through `φ mod α`; `…coe_eq_of_pt_eq` the converse off the line.
* **Two facts about `H_α`** — `GX.SphHemiConePoint.continuousAt_θ` (off the apex the direction
  is continuous, from `sin σ₁ sin σ₂ (1 − cos δ) ≤ 1 − cos d`, `…sin_mul_sin_mul_le`) and
  `GX.SphHemiCone.continuous_mk_polar` (polar coordinates with a continuous radius).
* **The static coordinates** — `GX.staticCoord α (T, ρ, φ) = (arcsin(T / √(1 + ρ²)),
  [arctan ρ, φ mod α])` and the inverse `…PushAngle.staticInv (t, [σ, θ])`, the point over
  `(sin t / cos σ, tan σ, θ)`, continuous on the whole of `ℝ × H_α` (`…continuous_staticInv`:
  uniformly in the angle at the apex, by compactness of `ℝ/αℤ`).
* **The chart** — `…lineStaticMap` (`lineCylHomeo⁻¹` then `staticCoord`, well defined on the
  kernel by the period), `…lineStaticHomeo : Susp.ball ε ≃ₜ staticWin ε` onto the open
  (`…isOpen_staticWin`) set `staticWin ε = {(t, x) | |t| < π/2, staticInv (t, x) ∈ Susp.ball ε}`;
  `…lineStaticHomeo_pt` (the formula), `…lineStaticHomeo_of_mem_O` (the vertex to
  `(0, apex)`), `…lineStaticHomeo_snd_eq_apex_iff` (apex exactly on the singular points: line
  points to `ℝ × {apex}`, regular points off it), `…lineStaticHomeo_singLine` (the line point of
  proper time `θ` goes to `(θ, apex)`, `t` is the proper time).
* **Assembly** — `…exists_lineStaticHomeo`: for every small `ε > 0` such a homeomorphism exists,
  with all of the above. **Instance** — `GX.GammaLinkCircle.DevData.exists_lineStatic_instance`:
  the elliptic circle of cone angle `π`, a chart onto an open neighbourhood of `(0, apex)` in
  `ℝ × H_π`.

## Hypothesis checklist

| N38 § 5 / the target | here |
|---|---|
| `L` time-like, angle data `A : Δ.PushAngle` | ✓ carried (time-like is implied by the frame of `A`) |
| `α` the cone angle, period `ψ φ′ − ψ φ ∈ ℤ ↔ φ′ − φ ∈ α ℤ` | ✓ `ψ_add_int_iff`, `α = C.coneAngle` for every `A` |
| « small `ε` » | ✓ every `0 < ε ≤ ε₀` |
| `lineCylHomeo⁻¹` then `(t, σ, φ mod α)`, `σ = arctan ρ`, `t = arcsin(T / √(1 + ρ²))` | ✓ `lineStaticMap`, `staticCoord` |
| onto an open neighbourhood of `(0, apex)` | ✓ `isOpen_staticWin`, `(0, apex) ∈ staticWin ε` |
| line points to `ℝ × {apex}` with `t` the proper time | ✓ `lineStaticHomeo_singLine` (`cos θ ≥ 0`, the arc of the line near the vertex) |
| regular points off the apex, the vertex to `(0, apex)` | ✓ |

## SCOPE (disclosed)

* **(a) The window.** The image is `staticWin ε`, open and containing `(0, apex)`; it is not
  computed as a product. `|t| < π/2` holds on it (the arc `cos t > 0` of the static time).
* **(b) Not here.** The causal comparison with `Causal.staticCausality (SphHemiCone α)` (the same
  map as a `Causal.ChartIso`) is T-bbs-s6-line-time; no causal statement is made.
* **(c) The quadric check** `−u² − T² + ρ² = −1` of N38 § 5 is not needed: the chart is the
  composite of `lineCylHomeo⁻¹` with an explicit homeomorphism of coordinates, whose inverse
  `(t, σ) ↦ (sin t / cos σ, tan σ)` is checked by `arcsin ∘ sin`, `arctan ∘ tan`,
  `cos (arctan ρ) = 1/√(1 + ρ²)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through `GX.Lorentz.SphericalCone` and `GX.BBS.LineCylinderChart`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-! ## 1. Two facts about `H_α` -/

namespace SphHemiConePoint

variable {α : ℝ}

/-- The radius is 1-Lipschitz. -/
theorem lipschitzWith_σ : LipschitzWith 1 fun p : SphHemiConePoint α => p.σ :=
  LipschitzWith.of_dist_le_mul fun p q => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_σ_sub_le_dist p q

/-- `sin σ₁ sin σ₂ (1 − cos δ) ≤ 1 − cos d`, `δ` the angle of the directions. -/
theorem sin_mul_sin_mul_le (p q : SphHemiConePoint α) :
    Real.sin p.σ * Real.sin q.σ * (1 - Real.cos (angDist p.θ q.θ)) ≤ 1 - Real.cos (dist p q) :=
  by
  rw [dist_def, cos_sphLaw]
  have h := Real.cos_le_one (p.σ - q.σ)
  rw [Real.cos_sub] at h
  nlinarith

/-- **Off the apex the direction is continuous.** -/
theorem continuousAt_θ {p : SphHemiConePoint α} (hp : 0 < p.σ) :
    ContinuousAt (fun q : SphHemiConePoint α => q.θ) p :=
  by
  have hs : 0 < Real.sin p.σ :=
    Real.sin_pos_of_pos_of_lt_pi hp (by linarith [p.σ_lt, Real.pi_pos])
  have hsin : Tendsto (fun q : SphHemiConePoint α => Real.sin q.σ) (𝓝 p) (𝓝 (Real.sin p.σ)) :=
    (Real.continuous_sin.comp lipschitzWith_σ.continuous).tendsto p
  have hd : Tendsto (fun q : SphHemiConePoint α => 1 - Real.cos (dist p q)) (𝓝 p) (𝓝 0) := by
    have := ((continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.dist continuous_id))).tendsto p :
        Tendsto (fun q : SphHemiConePoint α => 1 - Real.cos (dist p q)) (𝓝 p) _)
    simpa using this
  have hev : ∀ᶠ q in 𝓝 p, Real.sin p.σ / 2 < Real.sin q.σ :=
    hsin.eventually (lt_mem_nhds (by linarith))
  have hc : 0 < Real.sin p.σ * (Real.sin p.σ / 2) := by positivity
  have hu : Tendsto (fun q : SphHemiConePoint α => 1 - Real.cos (angDist p.θ q.θ)) (𝓝 p)
      (𝓝 0) := by
    have hR : Tendsto (fun q : SphHemiConePoint α =>
        (1 - Real.cos (dist p q)) / (Real.sin p.σ * (Real.sin p.σ / 2))) (𝓝 p) (𝓝 0) := by
      simpa using hd.div_const (Real.sin p.σ * (Real.sin p.σ / 2))
    refine squeeze_zero' (Eventually.of_forall fun q => by
      linarith [Real.cos_le_one (angDist p.θ q.θ)]) ?_ hR
    filter_upwards [hev] with q hq
    rw [le_div_iff₀ hc]
    have h1 := sin_mul_sin_mul_le p q
    have h2 : 0 ≤ 1 - Real.cos (angDist p.θ q.θ) := by
      linarith [Real.cos_le_one (angDist p.θ q.θ)]
    have h3 : (1 - Real.cos (angDist p.θ q.θ)) * (Real.sin p.σ * (Real.sin p.σ / 2)) ≤
        (1 - Real.cos (angDist p.θ q.θ)) * (Real.sin p.σ * Real.sin q.σ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq.le hs.le) h2
    linarith
  have ha : Tendsto (fun q : SphHemiConePoint α => angDist p.θ q.θ) (𝓝 p) (𝓝 0) := by
    have e : (fun q : SphHemiConePoint α => angDist p.θ q.θ) =
        fun q => Real.arccos (1 - (1 - Real.cos (angDist p.θ q.θ))) := funext fun q => by
      rw [sub_sub_cancel, Real.arccos_cos (angDist_nonneg _ _) (angDist_le_pi _ _)]
    rw [e]
    have := (Real.continuous_arccos.tendsto (1 - 0)).comp (tendsto_const_nhds.sub hu)
    simpa [Function.comp_def] using this
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine ha.congr' ?_
  filter_upwards [ha.eventually (gt_mem_nhds Real.pi_pos)] with q hq
  have : ‖p.θ - q.θ‖ < Real.pi := by
    rcases min_lt_iff.1 hq with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  rw [angDist, min_eq_left this.le, dist_eq_norm, norm_sub_rev]

end SphHemiConePoint

namespace SphHemiCone

variable {α : ℝ}

/-- Polar coordinates with a continuous radius are continuous into `H_α`. -/
theorem continuous_mk_polar {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ u, 0 ≤ f u)
    (h1 : ∀ u, f u < Real.pi / 2) :
    Continuous fun x : ℝ × AddCircle α => mk ⟨f x.1, x.2, h0 x.1, h1 x.1⟩ :=
  by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hb : ∀ x : ℝ × AddCircle α, dist (mk ⟨f x.1, x.2, h0 x.1, h1 x.1⟩ : SphHemiCone α)
      (mk ⟨f y.1, y.2, h0 y.1, h1 y.1⟩) ≤ |f x.1 - f y.1| + ‖x.2 - y.2‖ := fun x => by
    rw [dist_mk, SphHemiConePoint.dist_def]
    refine (sphLaw_le_abs_sub_add (SphHemiConePoint.abs_σ_sub_le _ _) _).trans
      (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (angDist_nonneg _ _)]
    exact min_le_left _ _
  have hc : Continuous fun x : ℝ × AddCircle α => |f x.1 - f y.1| + ‖x.2 - y.2‖ := by
    have h1 : Continuous fun x : ℝ × AddCircle α => f x.1 := hf.comp continuous_fst
    fun_prop
  have h00 : |f y.1 - f y.1| + ‖y.2 - y.2‖ = 0 := by simp
  refine squeeze_zero (fun _ => dist_nonneg) hb ?_
  have := hc.tendsto y
  rwa [h00] at this

end SphHemiCone

/-- **The static coordinates** `(t, [σ, φ mod α])`, `t = arcsin(T / √(1 + ρ²))`, `σ = arctan ρ`,
of `x = (T, ρ, φ)` (`ρ` clamped at `0`). -/
def staticCoord (α : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × SphHemiCone α :=
  (Real.arcsin (x.1 / √(1 + x.2.1 ^ 2)),
    SphHemiCone.mk ⟨Real.arctan (max x.2.1 0), x.2.2,
      Real.arctan_nonneg.2 (le_max_right _ _), Real.arctan_lt_pi_div_two _⟩)

theorem continuous_staticCoord (α : ℝ) : Continuous (staticCoord α) :=
  by
  refine Continuous.prodMk ?_ ?_
  · refine Real.continuous_arcsin.comp (continuous_fst.div (by fun_prop) fun x => ?_)
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  · have h := SphHemiCone.continuous_mk_polar (α := α) (f := fun u => Real.arctan (max u 0))
      (by fun_prop) (fun u => Real.arctan_nonneg.2 (le_max_right _ _))
      (fun u => Real.arctan_lt_pi_div_two _)
    exact h.comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => (x.2.1, (x.2.2 : AddCircle α)))

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- On the arc `cos θ ≥ 0` the proper time lies in `[−π/2, π/2]`. -/
theorem abs_lineTheta_le_of_cos_nonneg {P : 𝕄} {s : ℝ} (hs : 0 ≤ Real.cos (lineTheta P s)) :
    |lineTheta P s| ≤ Real.pi / 2 := by
  have hI := lineTheta_mem_Ioo P s
  refine abs_le.2 ⟨?_, ?_⟩
  · by_contra hn
    rw [not_le] at hn
    have : Real.cos (lineTheta P s) < 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [hI.1])
    linarith
  · by_contra hn
    rw [not_le] at hn
    have : Real.cos (lineTheta P s) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hn (by linarith [hI.2])
    linarith

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable {Δ : C.DevData}

namespace PushAngle

variable (A : Δ.PushAngle)

/-! ## 2. The period of the angle section -/

/-- The angle `Φ` of `exists_angle` composed with `ψ` is the identity up to a multiple of `2π`. -/
theorem exists_angle_comp_ψ : ∃ (Φ : ℝ → ℝ) (c : ℝ) (k : ℤ), (∀ s, Φ (s + 1) = Φ s + c) ∧
    Function.Injective Φ ∧ C.coneAngle = |c| ∧ ∀ φ, Φ (A.ψ φ) = φ + k * (2 * Real.pi) := by
  obtain ⟨Φ, c, hΦc, hΦ, hΦ1, hΦi, -, hcone⟩ := Δ.exists_angle A.F
  have hexp : ∀ φ, Circle.exp (Φ (A.ψ φ)) = Circle.exp φ := fun φ => by
    apply Circle.ext
    have hN : (‖A.F.cz (Δ.vlift (A.ψ φ))‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 (Δ.cz_vlift_ne A.F _)
    rw [hΦ, div_eq_iff hN]
    conv_lhs => rw [A.cz_vlift φ]
    ring
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq (φ₁ := fun φ => Φ (A.ψ φ)) (φ₂ := id)
    (hΦc.comp A.continuous_ψ) continuous_id hexp
  exact ⟨Φ, c, k, hΦ1, hΦi, hcone, hk⟩

/-- **The period of the angle section is the cone angle**: `ψ (φ + m α) = ψ φ + m ε` for one sign
`ε = ±1` (the orientation of `A`), `α = C.coneAngle`. -/
theorem exists_sign_ψ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ (φ : ℝ) (m : ℤ), A.ψ (φ + m * C.coneAngle) = A.ψ φ + m * ε :=
  by
  obtain ⟨Φ, c, k, hΦ1, hΦi, hcone, hΦψ⟩ := A.exists_angle_comp_ψ
  have hn : ∀ (n : ℤ) s, Φ (s + n) = Φ s + n * c := fun n s => by
    simpa using add_int_mul_of_add hΦ1 n s
  obtain ⟨ε, hε, hc⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ c = ε * C.coneAngle := by
    rcases abs_choice c with h | h
    · exact ⟨1, Or.inl rfl, by rw [hcone, h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [hcone, h]; push_cast; ring⟩
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with h | h <;> subst h <;> norm_num
  refine ⟨ε, hε, fun φ m => hΦi ?_⟩
  have := hn (m * ε) (A.ψ φ)
  push_cast at this
  rw [this, hΦψ, hΦψ, hc]
  linear_combination (-(m * C.coneAngle)) * hε2

/-- `ψ` is injective (`PushAngle` does not ask it). -/
theorem ψ_injective : Function.Injective A.ψ :=
  by
  obtain ⟨Φ, -, k, -, -, -, hΦψ⟩ := A.exists_angle_comp_ψ
  intro a b h
  have := congrArg Φ h
  rw [hΦψ, hΦψ] at this
  linarith

/-- **The period**: `ψ φ' − ψ φ ∈ ℤ` exactly when `φ' − φ ∈ α ℤ`, `α = C.coneAngle`. -/
theorem ψ_add_int_iff (φ φ' : ℝ) :
    (∃ n : ℤ, A.ψ φ' = A.ψ φ + n) ↔ ∃ m : ℤ, φ' = φ + m * C.coneAngle :=
  by
  obtain ⟨ε, hε, hψ⟩ := A.exists_sign_ψ
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with h | h <;> subst h <;> norm_num
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n * ε, A.ψ_injective ?_⟩
    rw [h, hψ]
    push_cast
    linear_combination (-(n : ℝ)) * hε2
  · rintro ⟨m, rfl⟩
    exact ⟨m * ε, by rw [hψ]; push_cast; ring⟩

/-- For `ρ ≥ 0`, the point over `(T, ρ, φ)` depends on `φ` only modulo the cone angle. -/
theorem pt_eq_of_coe_eq {T ρ φ φ' : ℝ} (hρ : 0 ≤ ρ)
    (h : (φ : AddCircle C.coneAngle) = φ') : A.pt (T, ρ, φ) = A.pt (T, ρ, φ') :=
  by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  rw [zsmul_eq_mul] at hm
  refine (A.pt_eq_pt_iff hρ hρ).2 ⟨rfl, rfl, Or.inr ((A.ψ_add_int_iff φ φ').2 ⟨m, ?_⟩)⟩
  linarith

/-- Off the line, the point determines `φ` modulo the cone angle. -/
theorem coe_eq_of_pt_eq {x x' : ℝ × ℝ × ℝ} (hx : 0 < x.2.1) (hx' : 0 ≤ x'.2.1)
    (h : A.pt x = A.pt x') : (x.2.2 : AddCircle C.coneAngle) = x'.2.2 :=
  by
  obtain ⟨-, -, h0 | hn⟩ := (A.pt_eq_pt_iff hx.le hx').1 h
  · exact absurd h0 hx.ne'
  · obtain ⟨m, hm⟩ := (A.ψ_add_int_iff _ _).1 hn
    refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩)
    rw [zsmul_eq_mul, hm]
    ring

/-! ## 3. The point over `(T, ρ, φ mod α)` -/

/-- The point over `(T, max ρ 0, φ)` as a function of `φ mod α`. -/
def ptCirc (w : (ℝ × ℝ) × AddCircle C.coneAngle) : Susp (BiSusp L) :=
  A.pt (w.1.1, max w.1.2 0, Function.surjInv
    (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples C.coneAngle)) w.2)

theorem ptCirc_coe (T ρ φ : ℝ) :
    A.ptCirc ((T, ρ), (φ : AddCircle C.coneAngle)) = A.pt (T, max ρ 0, φ) :=
  A.pt_eq_of_coe_eq (le_max_right _ _) (Function.surjInv_eq _ _)

theorem continuous_ptCirc : Continuous A.ptCirc :=
  by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ × ℝ → ℝ × ℝ)
      ((↑) : ℝ → AddCircle C.coneAngle)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← hq.continuous_comp_iff]
  have e : A.ptCirc ∘ Prod.map id ((↑) : ℝ → AddCircle C.coneAngle) =
      fun w : (ℝ × ℝ) × ℝ => A.pt (w.1.1, max w.1.2 0, w.2) :=
    funext fun w => A.ptCirc_coe w.1.1 w.1.2 w.2
  rw [e]
  exact A.continuous_pt.comp (by fun_prop)

/-- On the line the angle does not matter. -/
theorem ptCirc_zero (T : ℝ) (θ θ' : AddCircle C.coneAngle) :
    A.ptCirc ((T, 0), θ) = A.ptCirc ((T, 0), θ') :=
  by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective θ'
  rw [A.ptCirc_coe, A.ptCirc_coe, max_self]
  exact (A.pt_eq_pt_iff le_rfl le_rfl).2 ⟨rfl, rfl, Or.inl rfl⟩

/-! ## 4. The static coordinates and their inverse -/

/-- The inverse in polar coordinates: the point over `(sin t / cos σ, tan σ, θ)`. -/
def staticInvPt (z : ℝ × SphHemiConePoint C.coneAngle) : Susp (BiSusp L) :=
  A.ptCirc ((Real.sin z.1 / Real.cos z.2.σ, Real.tan z.2.σ), z.2.θ)

theorem continuous_staticInvPt : Continuous A.staticInvPt :=
  by
  haveI : Fact (0 < C.coneAngle) := ⟨GammaLinkCircle.coneAngle_pos_of_timelike A.minkQ_pt_neg⟩
  have hσ : Continuous fun z : ℝ × SphHemiConePoint C.coneAngle => z.2.σ :=
    SphHemiConePoint.lipschitzWith_σ.continuous.comp continuous_snd
  have hcos : ∀ z : ℝ × SphHemiConePoint C.coneAngle, Real.cos z.2.σ ≠ 0 :=
    fun z => (z.2.cos_σ_pos).ne'
  have hF : Continuous fun z : ℝ × SphHemiConePoint C.coneAngle =>
      (Real.sin z.1 / Real.cos z.2.σ, Real.tan z.2.σ) := by
    refine Continuous.prodMk ((Real.continuous_sin.comp continuous_fst).div
      (Real.continuous_cos.comp hσ) hcos) ?_
    have e : (fun z : ℝ × SphHemiConePoint C.coneAngle => Real.tan z.2.σ) =
        fun z => Real.sin z.2.σ / Real.cos z.2.σ := funext fun z => Real.tan_eq_sin_div_cos _
    rw [e]
    exact (Real.continuous_sin.comp hσ).div (Real.continuous_cos.comp hσ) hcos
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  rcases z₀.2.σ_nonneg.eq_or_lt with h0 | hpos
  · -- at the apex: uniformly in the angle, `ℝ/αℤ` being compact
    intro N hN
    set w₀ : ℝ × ℝ := (Real.sin z₀.1 / Real.cos z₀.2.σ, Real.tan z₀.2.σ) with hw₀
    have hw₀2 : w₀.2 = 0 := by rw [hw₀, ← h0, Real.tan_zero]
    have hval : ∀ θ : AddCircle C.coneAngle, A.ptCirc (w₀, θ) = A.staticInvPt z₀ := fun θ => by
      have e : w₀ = (w₀.1, 0) := Prod.ext rfl hw₀2
      show A.ptCirc (w₀, θ) = A.ptCirc (w₀, z₀.2.θ)
      rw [e]
      exact A.ptCirc_zero _ _ _
    have hall : ∀ θ ∈ (univ : Set (AddCircle C.coneAngle)),
        ∀ᶠ y : (ℝ × ℝ) × AddCircle C.coneAngle in 𝓝 (w₀, θ), A.ptCirc (y.1, y.2) ∈ N :=
      fun θ _ => A.continuous_ptCirc.continuousAt.preimage_mem_nhds (by rw [hval]; exact hN)
    have htube := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun w θ => A.ptCirc (w, θ) ∈ N) hall
    have hFt : Tendsto (fun z : ℝ × SphHemiConePoint C.coneAngle =>
        (Real.sin z.1 / Real.cos z.2.σ, Real.tan z.2.σ)) (𝓝 z₀) (𝓝 w₀) := hF.tendsto z₀
    exact (hFt.eventually htube).mono fun z hz => hz z.2.θ (mem_univ _)
  · have hθ : ContinuousAt (fun z : ℝ × SphHemiConePoint C.coneAngle => z.2.θ) z₀ :=
      (SphHemiConePoint.continuousAt_θ hpos).comp continuousAt_snd
    exact A.continuous_ptCirc.continuousAt.comp (hF.continuousAt.prodMk hθ)

/-- **The inverse static chart** on `ℝ × H_α`. -/
def staticInv (z : ℝ × SphHemiCone C.coneAngle) : Susp (BiSusp L) :=
  SeparationQuotient.lift (fun q => A.staticInvPt (z.1, q)) (fun q q' h => by
    haveI : T2Space (BiSusp L) := C.t2Space_susp
    exact ((Inseparable.refl z.1).prod h).map A.continuous_staticInvPt |>.eq) z.2

theorem staticInv_mk (t : ℝ) (q : SphHemiConePoint C.coneAngle) :
    A.staticInv (t, SphHemiCone.mk q) = A.staticInvPt (t, q) := rfl

theorem continuous_staticInv : Continuous A.staticInv :=
  by
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ)
      (SeparationQuotient.mk : SphHemiConePoint C.coneAngle → SphHemiCone C.coneAngle)) :=
    IsOpenQuotientMap.id.prodMap SeparationQuotient.isOpenQuotientMap_mk
  exact hq.continuous_comp_iff.1 A.continuous_staticInvPt

/-- `staticInv ∘ staticCoord` is the identity on `ρ ≥ 0`, `|T| < 1`, inside the window. -/
theorem staticInv_staticCoord {x : ℝ × ℝ × ℝ} (hρ : 0 ≤ x.2.1) (hT : |x.1| < 1) :
    A.staticInv (staticCoord C.coneAngle x) = A.pt x ∧ |(staticCoord C.coneAngle x).1| < Real.pi / 2 :=
  by
  obtain ⟨T, ρ, φ⟩ := x
  simp only at hρ hT
  have hm : max ρ 0 = ρ := max_eq_left hρ
  have hS : 0 < √(1 + ρ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hS1 : 1 ≤ √(1 + ρ ^ 2) := by
    have := Real.sqrt_le_sqrt (by nlinarith : (1 : ℝ) ≤ 1 + ρ ^ 2)
    rwa [Real.sqrt_one] at this
  have hu : |T / √(1 + ρ ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hS, div_lt_one hS]
    exact lt_of_lt_of_le hT hS1
  have hu' := abs_lt.1 hu
  constructor
  · show A.ptCirc ((Real.sin (Real.arcsin (T / √(1 + ρ ^ 2))) /
        Real.cos (Real.arctan (max ρ 0)), Real.tan (Real.arctan (max ρ 0))),
        (φ : AddCircle C.coneAngle)) = A.pt (T, ρ, φ)
    rw [A.ptCirc_coe, hm, Real.sin_arcsin hu'.1.le hu'.2.le, Real.cos_arctan, Real.tan_arctan,
      hm]
    congr 1
    have : T / √(1 + ρ ^ 2) / (1 / √(1 + ρ ^ 2)) = T := by field_simp
    rw [this]
  · exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arcsin.2 hu'.1, Real.arcsin_lt_pi_div_two.2 hu'.2⟩

/-- Every `(t, x)`, `|t| < π/2`, is the static coordinate of the point it is sent to. -/
theorem exists_staticCoord_eq (z : ℝ × SphHemiCone C.coneAngle) (hz : |z.1| < Real.pi / 2) :
    ∃ x : ℝ × ℝ × ℝ, 0 ≤ x.2.1 ∧ A.pt x = A.staticInv z ∧ staticCoord C.coneAngle x = z :=
  by
  obtain ⟨t, x⟩ := z
  obtain ⟨q, rfl⟩ := SphHemiCone.mk_surjective x
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective q.θ
  simp only at hz
  have hcos := q.cos_σ_pos
  have htan : 0 ≤ Real.tan q.σ := by
    rw [Real.tan_eq_sin_div_cos]; exact div_nonneg q.sin_σ_nonneg hcos.le
  have harc : Real.arctan (Real.tan q.σ) = q.σ :=
    Real.arctan_tan (by linarith [q.σ_nonneg, Real.pi_pos]) q.σ_lt
  have hsq : √(1 + Real.tan q.σ ^ 2) = 1 / Real.cos q.σ := by
    have h := Real.cos_arctan (Real.tan q.σ)
    rw [harc] at h
    rw [h, one_div_one_div]
  have ht := abs_lt.1 hz
  refine ⟨(Real.sin t / Real.cos q.σ, Real.tan q.σ, φ), htan, ?_, ?_⟩
  · show _ = A.ptCirc ((Real.sin t / Real.cos q.σ, Real.tan q.σ), q.θ)
    rw [← hφ, A.ptCirc_coe, max_eq_left htan]
  · refine Prod.ext ?_ ?_
    · show Real.arcsin (Real.sin t / Real.cos q.σ / √(1 + Real.tan q.σ ^ 2)) = t
      rw [hsq, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hcos.ne']
      exact Real.arcsin_sin ht.1.le ht.2.le
    · show SphHemiCone.mk _ = SphHemiCone.mk q
      congr 1
      exact SphHemiConePoint.ext (by simp only [max_eq_left htan, harc]) hφ

/-- The static coordinates are constant on the fibres of `pt` (the period). -/
theorem staticCoord_eq_of_pt_eq {x x' : ℝ × ℝ × ℝ} (hx : 0 ≤ x.2.1) (hx' : 0 ≤ x'.2.1)
    (h : A.pt x = A.pt x') : staticCoord C.coneAngle x = staticCoord C.coneAngle x' :=
  by
  obtain ⟨T, ρ, φ⟩ := x
  obtain ⟨T', ρ', φ'⟩ := x'
  obtain ⟨hT, hρ, h0 | -⟩ := (A.pt_eq_pt_iff hx hx').1 h
  · simp only at hT hρ h0
    subst hT hρ h0
    refine Prod.ext rfl ?_
    show SphHemiCone.mk _ = SphHemiCone.mk _
    exact SphHemiCone.mk_eq_mk_of_σ_eq_zero (by simp) (by simp)
  · simp only at hT hρ hx
    subst hT hρ
    rcases hx.eq_or_lt with h0 | hpos
    · subst h0
      refine Prod.ext rfl ?_
      show SphHemiCone.mk _ = SphHemiCone.mk _
      exact SphHemiCone.mk_eq_mk_of_σ_eq_zero (by simp) (by simp)
    · have hc := A.coe_eq_of_pt_eq (x := (T, ρ, φ)) (x' := (T, ρ, φ')) hpos hx' h
      refine Prod.ext rfl ?_
      show SphHemiCone.mk _ = SphHemiCone.mk _
      congr 1
      exact SphHemiConePoint.ext rfl hc

/-- The apex is reached exactly on the line. -/
theorem staticCoord_snd_eq_apex_iff {x : ℝ × ℝ × ℝ} (hx : 0 ≤ x.2.1) :
    (staticCoord C.coneAngle x).2 = SphHemiCone.apex ↔ x.2.1 = 0 :=
  by
  rw [← SphHemiCone.rad_eq_zero]
  show SphHemiCone.rad (SphHemiCone.mk _) = 0 ↔ _
  rw [SphHemiCone.rad_mk]
  show Real.arctan (max x.2.1 0) = 0 ↔ _
  rw [Real.arctan_eq_zero_iff, max_eq_left hx]

/-! ## 5. The chart -/

/-- **The static chart**: `lineCylHomeo⁻¹` followed by the static coordinates. -/
def lineStaticMap {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (y : (Susp.ball ε : Set (Susp (BiSusp L)))) : ℝ × SphHemiCone C.coneAngle :=
  Quotient.lift (fun x : A.lineCylDom ε => staticCoord C.coneAngle x.1)
    (fun x x' hxx' => A.staticCoord_eq_of_pt_eq x.2.1 x'.2.1
      (congrArg Subtype.val (Setoid.ker_def.1 hxx')))
    ((A.lineCylHomeo h).symm y)

theorem lineStaticMap_lineCylMap {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (x : A.lineCylDom ε) : A.lineStaticMap h (A.lineCylMap ε x) = staticCoord C.coneAngle x.1 :=
  by
  unfold lineStaticMap
  rw [← A.lineCylHomeo_mk h x, Homeomorph.symm_apply_apply]
  rfl

theorem continuous_lineStaticMap {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε)) :
    Continuous (A.lineStaticMap h) :=
  (Continuous.quotient_lift ((continuous_staticCoord _).comp continuous_subtype_val) _).comp
    (A.lineCylHomeo h).symm.continuous

/-- The target window: `|t| < π/2` and the inverse lands in the ball. -/
def staticWin (ε : ℝ≥0) : Set (ℝ × SphHemiCone C.coneAngle) :=
  {z | |z.1| < Real.pi / 2 ∧ A.staticInv z ∈ (Susp.ball ε : Set (Susp (BiSusp L)))}

theorem isOpen_staticWin (ε : ℝ≥0) : IsOpen (A.staticWin ε) :=
  (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
    ((Susp.isOpen_ball ε).preimage A.continuous_staticInv)

theorem lineStaticMap_mem {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (y : (Susp.ball ε : Set (Susp (BiSusp L)))) :
    A.lineStaticMap h y ∈ A.staticWin ε := by
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [lineStaticMap_lineCylMap]
  obtain ⟨h1, h2⟩ := A.staticInv_staticCoord x.2.1 (hT x.1 x.2)
  exact ⟨h2, by rw [h1]; exact x.2.2⟩

/-- **The static chart is a homeomorphism** from `Susp.ball ε` onto `staticWin ε`, when the chart
of `LineCylinderChart` is a quotient map and `|T| < 1` on its domain. -/
def lineStaticHomeo {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) :
    (Susp.ball ε : Set (Susp (BiSusp L))) ≃ₜ A.staticWin ε :=
  { toFun := fun y => ⟨A.lineStaticMap h y, A.lineStaticMap_mem h hT y⟩
    invFun := fun z => ⟨A.staticInv z.1, z.2.2⟩
    left_inv := fun y => by
      obtain ⟨x, rfl⟩ := h.surjective y
      apply Subtype.ext
      show A.staticInv (A.lineStaticMap h (A.lineCylMap ε x)) = A.pt x.1
      rw [lineStaticMap_lineCylMap]
      exact (A.staticInv_staticCoord x.2.1 (hT x.1 x.2)).1
    right_inv := fun z => by
      obtain ⟨x, hx0, hpt, hco⟩ := A.exists_staticCoord_eq z.1 z.2.1
      apply Subtype.ext
      have hxd : x ∈ A.lineCylDom ε := ⟨hx0, hpt ▸ z.2.2⟩
      have e : (⟨A.staticInv z.1, z.2.2⟩ : (Susp.ball ε : Set (Susp (BiSusp L)))) =
          A.lineCylMap ε ⟨x, hxd⟩ := Subtype.ext hpt.symm
      show A.lineStaticMap h ⟨A.staticInv z.1, z.2.2⟩ = z.1
      rw [e, lineStaticMap_lineCylMap, hco]
    continuous_toFun := (A.continuous_lineStaticMap h).subtype_mk _
    continuous_invFun := (A.continuous_staticInv.comp continuous_subtype_val).subtype_mk _ }

theorem lineStaticHomeo_apply {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (y : (Susp.ball ε : Set (Susp (BiSusp L)))) :
    (A.lineStaticHomeo h hT y : ℝ × SphHemiCone C.coneAngle) = A.lineStaticMap h y :=
  rfl

/-- **The formula**: the point over `x` goes to its static coordinates. -/
theorem lineStaticHomeo_pt {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) {x : ℝ × ℝ × ℝ} (hx : x ∈ A.lineCylDom ε) :
    (A.lineStaticHomeo h hT ⟨A.pt x, hx.2⟩ : ℝ × SphHemiCone C.coneAngle) =
      staticCoord C.coneAngle x :=
  A.lineStaticMap_lineCylMap h ⟨x, hx⟩

/-- **Line points to `ℝ × {apex}`, regular points off the apex**: the image is on `ℝ × {apex}`
exactly at the singular points. -/
theorem lineStaticHomeo_snd_eq_apex_iff {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (κ : ℝ) (y : (Susp.ball ε : Set (Susp (BiSusp L)))) :
    (A.lineStaticHomeo h hT y : ℝ × SphHemiCone C.coneAngle).2 = SphHemiCone.apex ↔
      y.1 ∈ (Δ.liftedSusp.kSuspStructure κ).sing := by
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [lineStaticHomeo_apply, lineStaticMap_lineCylMap, staticCoord_snd_eq_apex_iff x.2.1,
    ← A.pt_mem_sing_iff κ x.2.1]
  rfl

/-- **The vertex goes to `(0, apex)`.** -/
theorem lineStaticHomeo_of_mem_O {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (y : (Susp.ball ε : Set (Susp (BiSusp L))))
    (hy : y.1 ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    (A.lineStaticHomeo h hT y : ℝ × SphHemiCone C.coneAngle) = (0, SphHemiCone.apex) := by
  obtain ⟨m, K, -, -, hb⟩ := Δ.exists_bounds_vlift A.F
  obtain ⟨x, rfl⟩ := h.surjective y
  have hr : ((A.pt x.1).r : ℝ) = 0 := by
    have : (A.pt x.1).r = 0 := hy
    rw [this]; rfl
  obtain ⟨x', hx', hρ', hT', hρK, -⟩ := A.exists_pt_eq_all (-1) hb (y := A.pt x.1)
    (by rw [hr, zero_mul]; exact zero_le_one)
  rw [hr, zero_mul] at hT' hρK
  obtain ⟨e1, e2, -⟩ := (A.pt_eq_pt_iff x.2.1 hρ').1 hx'.symm
  have hT0 : x.1.1 = 0 := by rw [e1]; exact abs_nonpos_iff.1 hT'
  have hρ0 : x.1.2.1 = 0 := by rw [e2]; exact le_antisymm hρK hρ'
  rw [lineStaticHomeo_apply, lineStaticMap_lineCylMap]
  refine Prod.ext ?_ ?_
  · show Real.arcsin (x.1.1 / √(1 + x.1.2.1 ^ 2)) = 0
    rw [hT0, zero_div, Real.arcsin_zero]
  · exact SphHemiCone.mk_eq_apex (by simp [hρ0])

/-- **The line point of proper time `θ` goes to `(θ, apex)`**: on the line, the static time is
the proper time (`GX.lineTheta`). -/
theorem lineStaticHomeo_singLine {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) {s : ℝ}
    (hs : 0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s)) :
    haveI := C.nonempty
    ∀ hy : singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))),
      (A.lineStaticHomeo h hT ⟨singLine L s, hy⟩ : ℝ × SphHemiCone C.coneAngle) =
        (lineTheta (C.pt : 𝕄) s, SphHemiCone.apex) := by
  haveI := C.nonempty
  intro hy
  have hpt := A.pt_sin_lineTheta hs 0
  have hx : ((Real.sin (lineTheta (C.pt : 𝕄) s), 0, 0) : ℝ × ℝ × ℝ) ∈ A.lineCylDom ε :=
    ⟨le_rfl, by rw [hpt]; exact hy⟩
  have e : (⟨singLine L s, hy⟩ : (Susp.ball ε : Set (Susp (BiSusp L)))) =
      ⟨A.pt (Real.sin (lineTheta (C.pt : 𝕄) s), 0, 0), hx.2⟩ := Subtype.ext hpt.symm
  rw [e, A.lineStaticHomeo_pt h hT hx]
  have hb := abs_le.1 (abs_lineTheta_le_of_cos_nonneg hs)
  refine Prod.ext ?_ ?_
  · show Real.arcsin (Real.sin (lineTheta (C.pt : 𝕄) s) / √(1 + (0 : ℝ) ^ 2)) = _
    rw [show (1 : ℝ) + 0 ^ 2 = 1 by norm_num, Real.sqrt_one, div_one]
    exact Real.arcsin_sin hb.1 hb.2
  · exact SphHemiCone.mk_eq_apex (by simp)

/-- **Small radii**: for every `ε ≤ ε₀`, the chart of `LineCylinderChart` is a quotient map and
`|T| < 1` on its domain. -/
theorem exists_lineStatic_radius : ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, ε ≤ ε₀ →
    Topology.IsQuotientMap (A.lineCylMap ε) ∧ ∀ x ∈ A.lineCylDom ε, |x.1| < 1 := by
  obtain ⟨ε₁, hε₁, hq⟩ := A.exists_isQuotientMap_lineCylMap
  obtain ⟨m, K, -, hK, hb⟩ := Δ.exists_bounds_vlift A.F
  have hc : 0 < |A.F.κ| + K := by positivity
  set ε₂ : ℝ≥0 := Real.toNNReal (1 / (|A.F.κ| + K)) with hε₂
  have hε₂r : (ε₂ : ℝ) = 1 / (|A.F.κ| + K) := Real.coe_toNNReal _ (by positivity)
  refine ⟨min ε₁ ε₂, lt_min hε₁ (Real.toNNReal_pos.2 (by positivity)), fun ε hε => ⟨hq ε
    (hε.trans (min_le_left _ _)), fun x hx => ?_⟩⟩
  have hr : ((A.pt x).r : ℝ) * (|A.F.κ| + K) < 1 := by
    have h1 : (A.pt x).r < ε₂ := lt_of_lt_of_le hx.2 (hε.trans (min_le_right _ _))
    have h2 : ((A.pt x).r : ℝ) < 1 / (|A.F.κ| + K) := by rw [← hε₂r]; exact_mod_cast h1
    rwa [lt_div_iff₀ hc] at h2
  obtain ⟨x', hx', hρ', hT', -, -⟩ := A.exists_pt_eq_all (-1) hb (y := A.pt x) hr.le
  obtain ⟨e1, -, -⟩ := (A.pt_eq_pt_iff hx.1 hρ').1 hx'.symm
  rw [e1]
  exact lt_of_le_of_lt hT' hr

/-- **The static chart of a time-like line, topological half** (N38 § 5): for every small
`ε > 0`, a homeomorphism from `Susp.ball ε` onto an open neighbourhood `W` of `(0, apex)` in
`ℝ × H_α`, `α = C.coneAngle`, given by the static coordinates on the chart of `LineCylinderChart`;
the vertex to `(0, apex)`, the singular points exactly to `ℝ × {apex}`, the line point of proper
time `θ` to `(θ, apex)`. -/
theorem exists_lineStaticHomeo : ∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → ε ≤ ε₀ →
    ∃ (W : Set (ℝ × SphHemiCone C.coneAngle))
      (e : (Susp.ball ε : Set (Susp (BiSusp L))) ≃ₜ W),
      IsOpen W ∧ ((0 : ℝ), SphHemiCone.apex) ∈ W ∧
      (∀ (x : ℝ × ℝ × ℝ) (hx : x ∈ A.lineCylDom ε),
        (e ⟨A.pt x, hx.2⟩ : ℝ × SphHemiCone C.coneAngle) = staticCoord C.coneAngle x) ∧
      (∀ y : (Susp.ball ε : Set (Susp (BiSusp L))), y.1 ∈ (Susp.O : Set (Susp (BiSusp L))) →
        (e y : ℝ × SphHemiCone C.coneAngle) = (0, SphHemiCone.apex)) ∧
      (∀ (κ : ℝ) (y : (Susp.ball ε : Set (Susp (BiSusp L)))),
        (e y : ℝ × SphHemiCone C.coneAngle).2 = SphHemiCone.apex ↔
          y.1 ∈ (Δ.liftedSusp.kSuspStructure κ).sing) ∧
      (haveI := C.nonempty
       ∀ s : ℝ, 0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s) →
        ∀ hy : singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))),
          (e ⟨singLine L s, hy⟩ : ℝ × SphHemiCone C.coneAngle) =
            (lineTheta (C.pt : 𝕄) s, SphHemiCone.apex)) := by
  haveI := C.nonempty
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨h, hT⟩ := hgood ε hεε₀
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  have hOb : singLine L 0 ∈ (Susp.ball ε : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε hO
  refine ⟨A.staticWin ε, A.lineStaticHomeo h hT, A.isOpen_staticWin ε, ?_,
    fun x hx => A.lineStaticHomeo_pt h hT hx, A.lineStaticHomeo_of_mem_O h hT,
    A.lineStaticHomeo_snd_eq_apex_iff h hT, fun s hs => A.lineStaticHomeo_singLine h hT hs⟩
  rw [← A.lineStaticHomeo_of_mem_O h hT ⟨singLine L 0, hOb⟩ hO]
  exact (A.lineStaticHomeo h hT ⟨singLine L 0, hOb⟩).2

end PushAngle

/-! ## 6. Instance -/

/-- **Instance**: the elliptic circle of cone angle `π` (a massive particle), with developing
data and angle data; its static chart is a homeomorphism from a ball about the vertex onto an
open neighbourhood of `(0, apex)` in `ℝ × H_π`, and a regular point goes off the apex. -/
theorem exists_lineStatic_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (A : Δ.PushAngle), C.coneAngle = Real.pi ∧ ∃ ε : ℝ≥0, 0 < ε ∧
      ∃ (W : Set (ℝ × SphHemiCone C.coneAngle))
        (e : (Susp.ball ε : Set (Susp (BiSusp L))) ≃ₜ W),
        IsOpen W ∧ ((0 : ℝ), SphHemiCone.apex) ∈ W ∧
        ∃ x : ℝ × ℝ × ℝ, ∃ hx : x ∈ A.lineCylDom ε,
          (e ⟨A.pt x, hx.2⟩ : ℝ × SphHemiCone C.coneAngle).2 ≠ SphHemiCone.apex := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  obtain ⟨ε₀, hε₀, hall⟩ := A.exists_lineStaticHomeo
  obtain ⟨W, e, hW, h0, hpt, -, hsing, -⟩ := hall ε₀ hε₀ le_rfl
  obtain ⟨δ, hδ, hdom⟩ := A.exists_mem_lineCylDom hε₀
  have h2 : (0 : ℝ) < δ / 2 := by linarith
  have hx : ((0, δ / 2, 0) : ℝ × ℝ × ℝ) ∈ A.lineCylDom ε₀ :=
    hdom _ h2.le (by show |(0 : ℝ)| + δ / 2 < δ; rw [abs_zero]; linarith)
  refine ⟨L, inferInstance, C, Δ, A, hθ, ε₀, hε₀, W, e, hW, h0, _, hx, fun he => ?_⟩
  exact A.pt_notMem_sing h2 ((hsing (-1) _).1 he)

end GammaLinkCircle.DevData

end GX
