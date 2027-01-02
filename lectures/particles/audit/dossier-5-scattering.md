# Dossier 5: the scattering space

For Chapter 8. Sources: `papers/bbs/NOTES-3+1.md` N3, N4, N5, N9, N11, N75; `lean-gx/scaffold/GXScaffold/Interaction`; the strict `lean-gx/GX/BBS`; BBS §§ 4, 5, 7; dossier 3; and a search in the literature of 2027-01-02 (§ 8).
**Marks.** **[L]** strict Lean. **[S]** scaffold, no `sorry`, not read by the author. **[H]** proved by hand, here or in the notes; a second reader is needed. **[Q]** quoted from the literature, seen in the text named. **[C]** conjecture. **[V]** to verify.

**Words.** All angles of particles are in `]0, 2π[`. `G = SO₀(1,2) = PSL(2,ℝ)`, `G̃` its universal cover acting on `ℝ`, `δ` the turn of `2π` (the generator of the centre). `R_p(θ) ∈ G` is the turn of angle `θ` around `p ∈ ℍ²`, `R̃_p(θ) ∈ G̃` its lift, for `θ` real.
A particle of angle `θ` has *deficit* `2π − θ` and *mass* `m = 1 − θ/2π ∈ ]0, 1[`. `β = θ/2` is the half-angle, as in dossier 3.

---

## 1. Structural points

### S1. The objects
**Definition (scattering sphere).** Let `θ = (θ₁, …, θ_a)`, `θ′ = (θ′₁, …, θ′_b)`, `a, b ≥ 1`. A *scattering sphere* of type `(θ; θ′)` is a causal singular HS-sphere `Σ` in situation 1 of the classification (one past disc `D₋`, one de Sitter annulus `A`, one future disc `D₊`), whose singular points are
`p₁, …, p_a ∈ D₋`, time-like of angles `θ_i`, and `q₁, …, q_b ∈ D₊`, time-like of angles `θ′_j`. The names are part of the datum.
An *isomorphism* is an HS-isomorphism which sends `p_i` to `p_i`, `q_j` to `q_j`. The **scattering space** `𝒮(θ; θ′)` is the set of the classes. `N = a + b`.
**Marked version.** Fix a sphere with `N` named points and a circle `c` which separates the two groups. A *marking* is a homeomorphism from it to `Σ` which respects the names and sends `c` to a circle of the annulus, up to isotopy. `𝒮^m(θ; θ′)` is the space of the marked classes. The mapping classes which respect the names and `c` act on it, and `𝒮` is the quotient.
*Advice:* the course needs the unmarked space first. The marking is needed only to speak of the holonomy as one element of a representation space (S5).
*Why « causal » is enough for the sign:* with `θ_i < 2π` and no other particle, `Σ` is positive.

### S2. Incoming and outgoing data
**Definition.** `𝒟(θ)` is the space of the *discs*: surfaces homeomorphic to an open disc, with a complete hyperbolic metric which has `a` named cone points of angles `θ_i`, no cusp, and a circle at infinity; up to isometries which preserve the orientation and the names.
The *incoming data* of `Σ` is `in(Σ) = [D₋] ∈ 𝒟(θ)`, the *outgoing data* `out(Σ) = [D₊] ∈ 𝒟(θ′)`. They contain more than the relative velocities when `a ≥ 3`: a disc knows also in which order, and on which side, the particles are passed.
**Lemma (the disc gives its circle).** The circle at infinity `C` of a disc carries a projective structure, with lifted holonomy `f ∈ G̃`. Then `f` is elliptic of angle `Θ ∈ ]0, 2π[`; or hyperbolic or parabolic, with a fixed point on `ℝ`; or `f = δ`, and then `a = 0`.
*Status:* [L] `GX.ScatterPair.isSlow_or_fixed` for `a ≥ 1` and angles `< 2π` (the two first cases, so the third one needs `a = 0`); [S] `GX.types_of_pair`, where the last case allows points of angle exactly `2π`. We write `𝒟^ell(θ)` for the first case, and `Θ` for its *total angle*, `M = 1 − Θ/2π` for its *total mass*.

### S3. The law of conservation
**Theorem.** Let `Σ` be a scattering sphere. Then `D₋` and `D₊` are in the elliptic case, **with the same total angle, as real numbers**: `Θ(D₋) = Θ(D₊) ∈ ]0, 2π[`. The two circles `C₋`, `C₊` are projectively isomorphic.
*Status.* [L] the isomorphism, and the equality of the lifted holonomies, of the angles and of the degrees: `GX.EndsProjective.projective_isomorphism`, `GX.EndsProjective.same_invariants`. Hypotheses there: `GX.IsSingularHSSurface`, `IsCausal`, `Σ ≃ S²`, `A.ThierryRegular` (situation 1), and every singular point of time-like type. No sign is asked. That the holonomies have no fixed point: [L] `GX.ScatterPair.lt_of_regular`. That `Θ < 2π` uses positive masses: [L] `GX.ScatterProduct.isSlow_of_lt` (before, [S] `GX.TheoremGData.of_future`, `GX.types_of_pair`).
**The formula.** With arcs from a base point of `C₋` to the `p_i`, in cyclic order, and `P_i` the holonomy around `p_i`: `hol(C₋) = P₁ ⋯ P_a`; the same for `C₊`; and `hol(C₋) = hol(C₊)` when `C₊` is run in the same sense as `C₋` (then the `P(q_j)` are turns in the negative sense of `Σ`, which are the positive turns of the future disc read on `ℍ²₋` by the antipodal map).
If both discs are oriented by `Σ`, the formula is `hol(C₋) hol(C₊) = 1`. *Status:* [S] `GX.theoremM`, `GX.SphereData.holIn_mul_holOut`, `GX.m3_printed_fails`; topology only, for any holonomy.
**With the lifts** (relation (N) of N9): `f = δ^{1−a} P̃₁ ⋯ P̃_a`, `P̃_i = R̃_{p_i}(θ_i)`. *Status:* [H] in general, by the Umlaufsatz. [L] `GX.ScatterProduct.holonomy_eq_total` if `f` has no fixed point, for some order and some centres `p_i`, those of the successive cuts; that the `P̃_i` are then the lifted holonomies of loops which do not cross the cuts is [H]. In the older files of the scaffold it is a hypothesis. N4 (M1) forgets `δ^{1−a}`.
**What it is in physics.** The holonomy is a momentum with values in a group; the product replaces the sum; the order matters. To first order in the masses it is `Σ m_i u_i`.

### S4. Every part of a scattering moves slower than light
**Theorem [H].** Let `D` be a disc in the elliptic case, and `c` a simple loop in `D` which surrounds some of its particles, at least one. Then the lifted holonomy around `c` is elliptic, of angle in `]0, 2π[`.
*Proof.* Let `g` be this lifted holonomy, and run through the other particles in order, so that `f = δ^{−k} P̃₁ ⋯ P̃_k g` after a choice of the base point, by (N). If `g(x) ≤ x` for one `x`, then, as `P̃(y) < δ(y) ` for every `y`, and the `P̃` are increasing, `f(x) < δ^{−k} δ^k x = x`. But `f(x) > x` for every `x`, as `f` is elliptic of positive angle. So `g(x) > x` for every `x`. By (F1), `g(x) < δx`. An element between `id` and `δ` without fixed point is elliptic, of angle in `]0, 2π[`. ∎
It is the local form of a theorem of Carroll, Farhi, Guth and Olum, `references/cfgo1994`: a system with time-like total momentum has no space-like subsystem. It uses no estimate. *On it rests* § 4.4.
*In Lean*, for a block of consecutive factors of the product `δ^{1−a} P̃₁ ⋯ P̃_a`: [L] `GX.Scatter.isSlow_part`; and a part is lighter than the whole, `GX.Scatter.angle_lt_of_part`. (N) for the whole disc: [L] `GX.ScatterProduct.holonomy_eq_total`. That a given loop in `D` is such a block stays [H].

### S5. The structure theorem: a collision is two discs and one angle
**Theorem [L], with the exceptions named below.** `GX.ScatterGlue.exists_collision`, `iso_iff`, `exists_gluings`, `exists_circle`. *Still [H]:* that a disc with at least two particles has no isometry but the identity ([L] for the disc of a triangle, `GX.ScatterGlue.isRigid_triangle`); what is said of `𝒟^ell` as a space. A disc is there a region with a collar, `GX.ScatterGlue.IsLightDisc`.
Assume that the two discs are elliptic with the same `Θ`. The scattering spheres with past disc `D₋` and future disc `D₊` are the gluings by a projective isomorphism `h : C₋ → C₊`, and two of them are isomorphic if and only if the `h` differ by an isometry of `D₋` and one of `D₊`. The set of the `h` is a circle of length `Θ`: it is a torsor under `ℝ/Θℤ`. So, as sets,
`𝒮(θ; θ′) = { (D₋, D₊, h) : Θ(D₋) = Θ(D₊) } / isometries`.
If `a, b ≥ 2`, the discs have no isometry except the identity, and `𝒮(θ; θ′) → 𝒟^ell(θ) ×_Θ 𝒟^ell(θ′)` has all its fibres equal to the circle `ℝ/Θℤ`, the **twist**. If `a = 1`, the disc is a cone, its rotations `ℝ/θ₁ℤ` act simply transitively on the twists, and `𝒮(θ₁; θ′) = {D₊ : Θ(D₊) = θ₁}`.
*Proof.* (1) The annulus. `A` is the strip `{x − 1 < y < x}` modulo `(f, f)`, in units where `δ` is `x ↦ x + 1`: [L] `GX.AnnulusNormalForm.annulus_normal_form`. The leaves of the first family of light rays give an isomorphism `h : C₋ → C₊`; it is the only one they induce, [L] `projective_isomorphism`.
(2) Given `h`, identify both circles with `ℝ/⟨f⟩` and glue the two discs to the strip: [L] for two annuli with conjugate `f`, `GX.AnnulusIso.exists_iso_of_conj`; the gluing of a disc: [L] `GX.ScatterGlue.exists_collision`, for a collision with given `h`. (3) The automorphisms of the strip act on the two circles by one element of the centraliser of `f` in `G̃`. This centraliser is `{R̃_c(s), s ∈ ℝ}` ([L] `GX.ScatterGlue.eq_rot_of_commute`; for `Θ ∈ 2πℤ` it is all of `G̃`, and the gluings are not a circle), and modulo `f = R̃_c(Θ)` it is `ℝ/Θℤ`.
(4) An isometry of a disc which preserves the orientation is a conformal automorphism of `𝔻`; if it fixes two cone points, it is the identity. ∎
**The other family of light rays** gives `h` followed by the twist of `−2π` (from the family `1` to the family `−1`): [L] `GX.ScatterGlue.IsCollision.other_family`; the same map if and only if `2π ∈ Θℤ`, `GX.ScatterGlue.turn_eq_iff`.
**Orientation.** An isomorphism here keeps the orientation. A disc of two particles is its own reflection; the reflection of a collision of two such discs changes `s` into `2π − s`, the angles being counted from a particle of each disc [H]. **Names.** Without them, if the two particles of a disc have the same angle, `s` and `s + Θ/2` are one collision [H]. This is a picture for the number `2π` which appears in S6: in the strip the two families join `(x, x)` to `(x, x−1)` and to `(x+1, x)`.
*Not covered:* a tachyon in the annulus, a photon on a circle.

### S6. The holonomy does not see everything
Let `𝓜(θ; θ′) = {(P₁, …, P_N) ∈ ∏ 𝒞_i : P₁ ⋯ P_N = 1}/G` be the *relative character variety*, `𝒞_i` the class of the turns of angle `θ_i`, and of angle `−θ′_j` for the outgoing ones. The holonomy is a map `hol : 𝒮^m → 𝓜`.
1. **It is a local homeomorphism.** [Q] Barbot, Bonsante, Schlenker, *Collisions II*, arXiv:1202.5753v2, Lemma 3.5: for HS-spheres near a given one, the holonomy is injective, and every admissible representation near it is obtained. Their Theorem 3.3 is the same for spacetimes. Their proof is Ehresmann–Thurston on the surface minus discs, then the uniqueness of the cone with a given turn.
2. **It is not injective [H].** The twists by `s` and `s + 2π` have the same holonomy, as `R_c(2π) = 1`. In `𝒮^m` the twist is in `ℝ`, and the fibres of `hol` contain the orbits of `2πℤ`. In `𝒮` the Dehn twist along `c` is the twist by `Θ`. So `s` and `s + 2π` are the same collision if and only if `2π ∈ Θℤ`, that is `Θ = 2π/k`.
   [L] for two into two: `GX.ScatterGlue.TwoTwo.sameMomenta`, `turn_not_iso`. Conversely [H], two collisions made of the same two discs have the same momenta, by a homeomorphism which is the identity on the discs, only if `s′ − s ∈ 2πℤ + Θℤ`: the proof is in lean-gx/campaign/T-gx-scatter-two-two/AUDIT-1.json. So the number `Θ`, not `2π`, is the length of the circle of the outcomes.
3. **The invariants which are lost** are the real angles: `𝓜` sees angles modulo `2π`. For positive masses each `θ_i` is known, and so is `Θ`. The twist is the only loss when `a, b ≤ 2`. For a disc with three particles there are others: see § 4.4.
4. **Which part of `𝓜` is reached.** With `−θ′_j` replaced by `2π − θ′_j`, the product of the lifts is `δ^a` (from (N)). For `b = 1` it is `δ^{N−1}`, the extreme value: these are the *supra-maximal* representations of Deroin and Tholozan, arXiv:1604.00330, whose space is **compact** [Q]. So the spaces of N3 are not « Teichmüller-type components », and the form is not the one of Weil and Petersson on a Teichmüller space: N3 (b) is to be corrected.

---

## 2. Incoming data, without group

**Theorem (uniformization of the discs) [Q], [V].** For all distinct points `z₁, …, z_a` of the unit disc `𝔻` and all `θ_i > 0` there is exactly one complete conformal metric of curvature `−1` on `𝔻` with cone points of angles `θ_i` at the `z_i`. So `𝒟(θ) = {(z₁, …, z_a) distinct}/Aut(𝔻)`: **for `a ≥ 2` a connected manifold of dimension `2a − 3`, the same for all the angles.**
*Sources:* Heins 1962; Hulin and Troyanov, *Prescribing curvature on open surfaces*, Math. Ann. 293 (1992), Theorem 3.1 for the comparison. Read here only through the appendix of arXiv:2611.32644 (Alekseev, Dalipi, Shatashvili), which writes the case of one cone point. The original for several points is to be read.
*Uniqueness by hand [H]:* let `e^{2u}g` and `g` be two such metrics. `u` tends to 0 at the circle (both have the same circle at infinity), is bounded at the `z_i`, and `Δ_g u = e^{2u} − 1`. Apply the maximum principle to `u + ε Σ log|z − z_i|`: `u ≤ 0`, and the same for `−u`. That a complete metric has the right behaviour at the circle is the point to quote.
**Three parts.** `𝒟(θ) = 𝒟^ell ⊔ 𝒟^par ⊔ 𝒟^hyp`: the incoming system is slower than light, at the speed of light, faster. By S3 and by the black hole theorem ([L] `GX.BlackHole.whole_surface`) the disc decides what can happen when no particle is a tachyon or a photon.
**Range of `Θ` [H].** On `𝒟^ell(θ)`, `a ≥ 2`, `Θ` takes all the values of `]0, Θ₀[` with `Θ₀ = 2π − Σ(2π − θ_i)`, and no other (so `𝒟^ell` is empty if `Θ₀ ≤ 0`). *In masses:* `Σ m_i < M < 1`. Bodies at rest have `M = Σ m_i`; motion adds mass.
*Proof.* Bring the points together: `Θ → Θ₀`, if `Θ₀ > 0`. Take them far: `f` is hyperbolic. `𝒟` is connected, so the values between are taken. That `Θ < Θ₀`: [H] for two particles, `Δ` being increasing in `η`; in general it is the condition of Theorem 4 of arXiv:1604.00330, for the `a + 1` angles `θ_i` and `2π − Θ` [Q]. ∎
**Corollary [H].** For `a, b ≥ 2`, `𝒮(θ; θ′)` is not empty if and only if the sum of the incoming masses and that of the outgoing masses are `< 1`. For `a = 1`, `b ≥ 2`: if and only if `Σ m′_j < m₁`. So a particle alone can break into lighter ones; the law of conservation does not forbid it.

---

## 3. The dimension is 2N − 6

**Theorem [H].** Let `N ≥ 3`. `𝒮(θ; θ′)` is empty or a manifold of dimension `2N − 6`. For `N = 2` it is a point if `θ₁ = θ′₁`, and empty if not.

**Step 1, the representations. Complete.** An element of `𝒞_i` is a turn of given angle, not 0 modulo `2π`, so it is its centre: `𝒞_i = ℍ²`. Let `μ : (ℍ²)^N → G`, `μ(p) = R_{p₁}(α₁) ⋯ R_{p_N}(α_N)`.
*`μ` is a submersion at `p` if the `p_i` are not all equal.* Put `Q_i = P₁ ⋯ P_i`. Moving `P_i` in its class by `ξ ∈ 𝔤` changes `μ`, read at 1 from the left, by `Ad(Q_{i−1})(1 − Ad P_i)ξ`. Let `η ∈ 𝔤` be orthogonal, for the invariant form, to all these vectors.
For `i = 1`, `η` is fixed by `Ad P₁`. If `η` is fixed by `P₁, …, P_{i−1}`, it is fixed by `Q_{i−1}`, and orthogonality for `i` says that `P_i` fixes it. So `η` is fixed by all the `P_i`. A vector fixed by a turn around `p_i` is a multiple of the axis `p_i`. Two centres are different, so `η = 0`. ∎
*In Lean:* [L] `GX.Scatter.mu_submersion_iff`, with the converse: if all the axes are on one line it is not a submersion.
So `μ⁻¹(1)`, without the points where all the `p_i` coincide, is a submanifold of dimension `2N − 3`. `G` acts on it freely, since an isometry which preserves the orientation and fixes two points of `ℍ²` is the identity; and properly, since it acts properly on `ℍ²`. So the quotient is a Hausdorff manifold of dimension `2N − 6`. ∎ *In Lean:* [L] `GX.Scatter.mod_t2`, `GX.Scatter.mod_secondCountable`, `GX.Scatter.mod_chart`, as a topological manifold. That it is smooth stays [H].
*(If all the centres coincide, the turns commute: one particle, in and out. This does not occur for `N ≥ 3`, since `a ≥ 2` or `b ≥ 2`, and distinct points of a disc with `Θ < Θ₀` do not have one centre. In `𝓜` of S6 these points occur when the sum of the angles is in `2πℤ`; they must be taken out: there the stabiliser is a circle.)*

**Step 2, from the representations to the spheres.** `hol : 𝒮^m → 𝓜` is a local homeomorphism (S6, 1), so `𝒮^m` is a manifold of this dimension. The mapping classes act properly on `𝒮^m`, and freely if `a ≥ 2` or `b ≥ 2` (S5, point 4). So `𝒮` is one too. *What is quoted:* Lemma 3.5 of *Collisions II*. *What is missing:* one definition of the topology of `𝒮^m`, and « properly ».

**A second count, by S5, which avoids the topology.** Two discs, `(2a − 3) + (2b − 3)`; one equation, `Θ(D₋) = Θ(D₊)`; one twist. Sum: `2N − 6`. The equation is regular: by Step 1 applied to the incoming points only, `p ↦ P₁ ⋯ P_a` is a submersion, and `Θ` is one on the elliptic elements. For `a = 1`, `b ≥ 2`: `(2b − 3) − 1 = 2b − 4 = 2N − 6`.

**For each type of particle the class has dimension 2** (a time-like direction for a massive particle, a space-like one for a tachyon or a hole of given strength, a light-like vector up to sign for a photon), and Step 1 holds as soon as the axes are not all equal: the kernel of `1 − Ad P` is always the axis. So at the level of `𝓜` the count `2N − 6` holds for every list of singular points of given classes, a hole included ([L] `GX.Scatter.count`).
**But the quotient is then not Hausdorff in general.** Two boosts whose axes have an end at infinity in common: the group acts freely near them, not properly, and two different orbits are not separated ([L] `GX.Scatter.boost_orbits_not_separated`). With the elements `A, B, B⁻¹, A⁻¹` this happens in `𝓜`. For massive particles alone the action is proper ([L] `GX.Scatter.action_proper`), and the quotient, without the systems where all the centres coincide, is a Hausdorff manifold ([L] `GX.Scatter.mod_t2`, `GX.Scatter.mod_chart`).

---

## 4. The first cases, in full

### 4.1 The formula for two particles
Two particles of half-angles `β₁`, `β₂` and relative rapidity `η > 0`. Put `Δ = cosh η sin β₁ sin β₂ − cos β₁ cos β₂`; it increases with `η`, from `−cos(β₁ + β₂)`.
- If `β₁ + β₂ > π`, every `η > 0` gives one disc. `𝒟^ell` is `Δ < 1`, and there `cos(Θ/2) = Δ`, `Θ` decreasing from `2(β₁ + β₂) − 2π` to 0. `𝒟^par` is `Δ = 1`. `𝒟^hyp` is `Δ > 1`, with a boost of rapidity `2ℓ`, `cosh ℓ = Δ`.
- If `β₁ + β₂ ≤ π`, there is a disc if and only if `Δ > 1`, and it is in `𝒟^hyp`.
*If `β₁ + β₂ < π` and `Δ ≤ 1`*, the surface has no circle at infinity: it closes, with a third incoming particle (a Big Crunch), or with a cusp if `Δ = 1`.
**Every disc with two particles is a double**, [L] in the elliptic case, as the past disc of the double of a triangle of `HS²`: `GX.ScatterPair.exists_triangle`, `exists_isDiscMap_two`, by another proof (cut at the particle which is on the smallest free horodisc). In the form which follows, and for the other circles, [H]: of the convex region of `ℍ²` bounded by the segment `[p₁p₂]` of length `η` and two half-lines which make the angles `β₁`, `β₂` with it. By § 2 (uniqueness) it is enough that these doubles give every class of `𝒟(2β₁, 2β₂)`, which is an interval by § 2: the conformal type of the double is continuous in `η`, and goes to the two ends of this interval. This answers the reservation at the end of S10 in dossier 3.
*In Lean, for the product of the two lifts, not for a disc:* [L] `GX.Scatter.pair_angle`; for `β₁ + β₂ < π` and `Δ < 1` the real angle is `−2 arccos Δ`, `GX.Scatter.pair_negative`.
**Polar coordinates.** When `Δ < 1`, the two half-lines continued backwards meet at a point `c`, the centre of the total momentum. Outside the triangle `c p₁ p₂` the disc is the cone of angle `Θ` with vertex `c`. So *far from the collision one sees one particle of angle `Θ`*.

### 4.2 Two into one
`𝒮(2β₁, 2β₂; 2γ)` is **one point** if `γ + π < β₁ + β₂`, and is empty if not. So « nothing is free » is right with the three angles given. If only the incoming pair is given, `γ` is given by `cos γ = Δ`.
*Status:* existence, with the iff, [L] `GX.HSTri.HSTriangle.interaction`, `exists_angles_iff`, `isRegularSphere`. Uniqueness, with the names: [L] `GX.ScatterPair.two_into_one_unique`.
**Example.** `β₁ = β₂ = 3π/4`: two particles of angle 270°, mass `1/4` each. Let `cosh η = (1 + √5)/2 = 1.6180…`, so `η = 1.0613`. Then `Δ = (cosh η − 1)/2 = 0.3090 = cos 72°`, `Θ = 144° = 4π/5`, and `M = 3/5`: larger than `1/4 + 1/4`, the difference `1/10` being the energy of the motion.
In the frame of the product, each particle has `cosh r = 1.3764`, speed `tanh r = 0.687`, and they come from two opposite directions of a circle of length 144°. In `ℍ²₋`, with `c = (−1, 0, 0)`: `p = (−cosh r, sinh r, 0)`, `p′ = (−cosh r, sinh r cos 72°, sinh r sin 72°)`. The product of the two turns has trace `−2cos 72°` in `SL(2, ℝ)`, checked by computer.
The thresholds for this pair: a hole if `cosh η > 3` (relative speed `0.943`), an extreme hole for `cosh η = 3`. For `cosh η = 5`: `Δ = 2`, `ℓ = 1.317`.

### 4.3 Two into two
Let `β₁ + β₂ > π` and `β′₁ + β′₂ > π`. Then `𝒮(2β₁, 2β₂; 2β′₁, 2β′₂)` is an open annulus, with the coordinates
`Θ ∈ ]0, 2 min(β₁ + β₂, β′₁ + β′₂) − 2π[` and the twist `s ∈ ℝ/Θℤ`.
`Θ` gives both rapidities, by `cos(Θ/2) = Δ(η) = Δ′(η′)`. **So, the incoming pair and all the masses being given, the outcomes form a circle of length `Θ`**: the direction of the outgoing pair.
*Status:* the circle of collisions of two given discs: [L] `GX.ScatterGlue.nonempty_twoTwo`, `TwoTwo.named_iso_iff`, with named particles; `incoming_not_enough`. That these are all the collisions with the four angles, `Θ` included: [L] `GX.ScatterPair.two_into_two_classification`. As a set; that it is an annulus for a topology on the collisions is not said. That each `Θ` of this interval is given by one and only one `η`: [L] `GX.Scatter.existsUnique_rapidity`.
**Example, continued.** With `cosh η = 1.6180` and outgoing angles 270°, 270°: `η′ = η`, and the outgoing pair leaves in the directions `s` and `s + 72°`, `s` in a circle of 144°. With outgoing angles 252° and 288° (masses `0.3`, `0.2`): `cosh η′ = 1.6498`. Masses `0.3` and `0.35` are not possible, since `0.65 > 3/5`.
**The holonomy does not see it.** Twists by `s` and `s + 360°` have one holonomy. Here `360° = 2·144° + 72°`: so the collisions of twists `s` and `s + 72°` are different (the particles are named), and have the same momenta. For equal masses the second one is the first with the two outgoing names exchanged; also, for the incoming pair 270°, 270°, with the two incoming names exchanged. This is because `360° = 2Θ + Θ/2`; it is not so for every `Θ`. With `Θ = 160°` (`cosh η = 1.3473`; outgoing 252° and 288°, `cosh η′ = 1.3652`), the four collisions `s`, `s + 40°`, `s + 80°`, `s + 120°` have the same momenta; without names there are two of them. *Status:* [L] `GX.ScatterGlue.TwoTwo.sameMomenta`, `turn_not_iso`, `example_same_momenta`.
The set of the outcomes for a given incoming pair, when nothing is fixed about what goes out, is the union over all `b` and all masses with `Σ m′_j < M`, or `b = 1`, `m′ = M`.

### 4.4 Two into three
`N = 5`, dimension 4. For a given incoming pair, so for a given `Θ`, the outcomes are `(s, D₊)`: the twist `s ∈ ℝ/Θℤ`, and `D₊` in the surface `F_Θ = {D₊ ∈ 𝒟(θ₃, θ₄, θ₅) : Θ(D₊) = Θ}`. It is not empty iff `λ > 0`, where `λ = Θ₀ − Θ`, `Θ₀ = θ₃ + θ₄ + θ₅ − 4π`.
**Coordinates.** Choose a loop around particles 4 and 5. By S4 its angle `Φ` is elliptic. With `c₄₅` its centre: `Φ` gives the rapidity of the pair 4, 5 (formula 4.1), and the distance of `c₄₅` to `p₃` (same formula with angles `Φ`, `θ₃`, total `Θ`). One parameter is left, the angle `s₄₅` of `p₃` seen from `c₄₅`. The bounds are `Θ + 2π − θ₃ ≤ Φ ≤ θ₄ + θ₅ − 2π`, an interval of length `λ`; in masses, `m₄ + m₅ ≤ M₄₅ ≤ M − m₃`. At the upper bound of `Φ`, `p₄ = p₅`; at the lower one, `p₃ = c₄₅`.
**Example.** `Θ = 144°` as before; outgoing angles 300° each (masses `1/6`, sum `1/2 < 3/5`). `Θ₀ = π`, `λ = π/5 = 36°`, `Φ ∈ ]204°, 240°[`. For `Φ = 225°`: `cosh η₄₅ = 1.4693`; the particles 4, 5 are at distance `0.5538` from `c₄₅`, and `p₃` at distance `0.8530` from it. For every `s₄₅` the product of the three turns has angle 144°, checked by computer for four values.
**A correction to N5.** N5 says: `s₄₅` is in `ℝ/Φℤ`, hence the law `Φ dΦ` of the angle of the pair on the whole interval. This is **not right on the whole interval [H]**.
- Near the lower bound, `p₃` is near `c₄₅`; to move `s₄₅` is to turn 4 and 5 around 3, and one comes back after `2π`, not after `Φ`.
- In between, `p₃` meets `p₄` or `p₅` when it is at the same distance from `c₄₅`.
- The loop around 4 and 5 is not determined by the disc: there are infinitely many, which differ by braids with 3. So « the angle of the pair 4, 5 » is not a function on `F_Θ`.
- If N5's law were right on `F_Θ`, its area would be `λ(Θ + 2π − θ₃ + λ/2)`, which is not symmetric in 3, 4, 5, although `F_Θ` and its form are.

---

## 5. Which case each stratum gives

All the particles massive. `g = 0`. « Free » is the dimension when the angles are given.

| incoming disc or surface | case (dossier 3, S8) | free | status |
|---|---|---|---|
| `𝒟^ell(θ)`, `a ≥ 1`, and `b ≥ 1` outgoing, `N ≥ 3` | 1. scattering | `2N − 6`; over one incoming disc, `a ≥ 2`: `2b − 3` if `b ≥ 2`, and one point if `b = 1`, `m′ = M` | [H] |
| `𝒟^hyp(θ)`, `a ≥ 2` | 2. one black hole, `cosh ℓ` given by the disc | `2a − 3`; `2a − 4` if the strength of the hole is given | case [L] `GX.BlackHole.whole_surface`; for `a = 2`, [L] `GX.GottHole.exists_iff`; that the disc determines the sphere, [H] below |
| `𝒟^par(θ)` | 2. one extreme hole | `2a − 4` | the same; no example in Lean with cone points |
| a past surface with `k ≥ 2` circles and `c` cusps | 2. `k` holes | `2a + 2c + 3k − 6` | [C], count of hyperbolic surfaces |
| a closed sphere, `a ≥ 3`, `Σ m_i > 2` | 3. Big Crunch | `2a − 6` | [Q] McOwen, Troyanov: one metric for each position of the points |
| nothing incoming | 3. Big Bang, or 4. a white and a black hole with at least one tachyon | `2N − 6` in `𝓜`, `N` counting the holes and tachyons | 4: [C]; the kite (E12) has `N = 3`, and nothing is free |

**Black hole: the disc determines the sphere [H].** The de Sitter region without tachyon is a quotient by `f`, and the centraliser of `f` (boosts, or null turns) acts on it and turns its circle transitively; so the gluing gives nothing free. The holonomy of the hole is that of `C₋` up to conjugation and inverse, [L] `GX.HoleHolonomy.table`.
**So, for massive incoming particles whose past surface is a disc, and no tachyon nor photon, the total momentum decides the case**: slower than light, scattering; otherwise a black hole. The second half is [L] in the form « the developing map of `C₋` is not onto ». For the first half: an elliptic `C₋` develops onto `ℝ`, and the other end of the de Sitter region is then a circle, not a hole. [H] for a region without tachyon: near a hole the lifted holonomy has a fixed point, and it is the same `f` at both ends. With a tachyon in the annulus it is not known here whether a hole can occur.

---

## 6. The symplectic form and the measure

**6.1 The form.** `𝓜` carries a symplectic form, once an invariant scalar product is chosen on `𝔤`. [Q] Goldman 1984 for closed surfaces; Guruprasad, Huebschmann, Jeffrey and Weinstein (arXiv:dg-ga/9510006) for given classes at the punctures; their introduction announces a method for « arbitrary, not necessarily compact, Lie groups ». Pulled back by `hol` it gives one on `𝒮^m`, and on `𝒮`.
**6.2 The twist is its flow.** [Q] Goldman 1986, Theorem 4.5: for a simple separating loop `γ` and an invariant function `F`, the flow of `F(hol γ)` conjugates one side by `exp(t F̂(hol γ))`, `F̂` the gradient of `F`. Stated for closed surfaces; for punctured spheres, [Q] Deroin and Tholozan, § 3.1, who refer to Goldman 2006.
**Normalisation (N4-3, N5-2 of the notes), settled.** With the trace form, the angle `Φ` of an elliptic element generates the twist at speed 2: Deroin–Tholozan, § 3.2, « π-periodic »; Maret, arXiv:2110.13896, Theorem C, `ω_G = ½ Σ dΦ_i ∧ ds_i`, up to sign, on the compact components. So **the form `2ω_G` is `Σ dΦ_i ∧ ds_i`, up to sign, with `s_i` the angle of the twist.** We use this one. The period of `s` in `𝓜` is `2π`; in `𝒮`, along the circle which separates in from out, it is `Θ`.
*Check by hand:* `J = ½(0 −1; 1 0)` is the turn of speed 1, `tr J² = −½`; for the scalar product `−2 tr` the gradient of the angle is `J`.
**6.3 The measure on the outcomes.** On `𝒮(θ; θ′)`, for `a, b ≥ 2`, `ω = ω₋ + dΘ ∧ ds + ω₊`, with `ω_±` the forms of the discs with `Θ` fixed [H from 6.2]. So on the outcomes of *one* incoming disc there is a canonical measure: **`ds × ω₊^{b−2}/(b−2)!`** on `(ℝ/Θℤ) × {D₊ : Θ(D₊) = Θ}`.

| collision | total measure of the outcomes of one incoming disc | status |
|---|---|---|
| 2 → 1 | one point | [H] |
| 2 → 2 | `Θ`; the direction is uniform on the circle | [H] given 6.2 |
| 2 → 3 | `Θ · ½(Θ₀² − Θ²)` `= Θ λ (Θ + λ/2)` | [C], checked numerically, see below |
| 2 → 3 in `𝓜` instead of `𝒮` | each factor replaced: `2π · 2πλ`, and there the law of `Φ` is **uniform** | [Q] Deroin–Tholozan, Theorem 4, volume `(πλ)^{n−3}/(n−3)!` with `ω_G` |

*The area of `F_Θ`.* Call `(i, j)` the pair with the shortest geodesic, `x` its length. Then `Φ_{ij}` and `s_{ij}` are well defined, and the area is the sum over the three pairs of the integrals `∫ dΦ |{s ∈ ℝ/Φℤ : p_k outside the triangle c p_i p_j, and at distance ≥ x from p_i and p_j}|`, distances in the double of 4.1. That no other geodesic is shorter is used, not proved. Numbers:

| angles `θ₃, θ₄, θ₅`; `Θ` | `λ` | numerical | `λ(Θ + λ/2)` | N5's law (pairs 45, 35, 34) |
|---|---|---|---|---|
| 5.7, 5.7, 5.7; 4.0 | 0.5336 | 2.27694 | 2.2769 | 2.588 |
| 5.9, 5.5, 5.2; 3.5 | 0.5336 | 2.01007 | 2.01008 | 2.215, 2.428, 2.588 |
| 6.0, 6.1, 5.0; 4.2 | 0.3336 | 1.45692 | 1.4569 | 1.551, 1.518, 1.885 |
| 5.0, 5.0, 5.0; 1.5 | 0.9336 | 1.8362 | 1.83628 | 3.034 |
| 6.2, 6.2, 6.2; 5.9 | 0.1336 | 0.79734 | 0.79734 | 0.8085 |

The same expression is, up to an even function of `Θ`, one of the cases of the volume of the moduli space of hyperbolic spheres with four cone points: Eberhardt and Turiaci, arXiv:2304.14948, (2.47), `V/2π² = −α₁² + (2 − α₂ − α₃ − α₄)²`, `α = θ/2π`. But their range is `Σ α < 2`, and ours is outside. Why the formula continues is not explained here.
**6.4 Comparison with special relativity.** N11 [H]: the phase space of three bodies is uniform in `M₄₅`, with total proportional to `√s − Σm`. In `𝓜` the law is the same exactly, without correction. In `𝒮` the total is `(2π)²(M − Σm′)(1 − (M + Σm′)/2)` times `Θ`: the correction of gravity is the factor `1 − (M + Σm′)/2`, in units where the largest mass is 1. This replaces N5's « (1 − 4G M₄₅) ».
**6.5 The author's question: does the space carry the law of what comes out?**
- *It carries a measure*, canonical up to one factor, and finite for 2 → 2 and 2 → 3. Divided by its total it is a probability **for the directions and the relative velocities, the number and the masses of the outgoing particles being given**. [H] for 2 → 2, [C] for 2 → 3; that it is finite for every `b` is [C].
- *That nature follows it* is a hypothesis of physics. No theorem can give it.
- *It does not choose the masses*: they are constants of the symplectic leaves. *It does not compare different numbers of particles*: the dimensions `2b − 3` are different. One must add a measure on the masses, and a constant for each particle.
- *It depends on the space.* `𝒮` and `𝓜` do not give the same law for 2 → 3. In `𝓜` collisions with the same momenta are one; in `𝒮` they are different collisions. For particles which are not named one divides by the permutations.
- *Nothing is said of holes*: with an incoming system faster than light the outcome is determined.

---

## 7. Photons, tachyons, dimension 3+1

**Photons.** A photon lies on one of the circles `C₋`, `C₊`, so it is neither in `D₋` nor in `D₊`, and the circle has two different holonomies. The one which counts in the total momentum is that of the side of the annulus; it is obtained from the other by one parabolic factor for each photon, which pushes forward if the photon attracts ([L] in the form of an inequality, `GX.SideLocal.Hyps.surjective_of_positiveGlue`).
Hence « the disc decides » is false with photons: two photons make a black hole although `D₋` is a whole `ℍ²` and its holonomy is `δ` ([L] `GX.PhotonPair.PhotonTriangle.sphere`, `momentum`). In the definition of `𝒮` the incoming data must then be `D₋` with the points of `C₋` marked, and with their forces. The count in `𝓜` stays `2N − 6`.
**Tachyons.** They are in the de Sitter region: neither before nor after the collision. « In → out » has no place for them: the two momenta differ by their factors, and the order matters. The formula (M4 of N4) is not written. The form of S5 is lost: the annulus has no normal form in the library. The two circles may have different angles. What remains [L]: the four cases, and the black hole theorem, hold with attracting tachyons.
*Advice:* Chapter 8 treats massive particles; photons and tachyons in one remark each, with the two-photon example.

**Dimension n+1.** *A straight space-like junction* of codimension three is a collision of dimension 2+1 times a Euclidean space: the same space `𝒮`, the same count [H; roadmap T-gx-leaf-reduction].
*A time-like junction* (strings in equilibrium) has a spherical surface with cone points as link. The group is `SO(3)`, compact; the count `2N − 6` is the same, for the same proof. No in and out.
*A light-like junction*: the group is that of the isometries of the Euclidean plane, and the link is two Euclidean planes joined along a circle. REVIEW.md § D knows no classification.
*The points of codimension four* (a vertex, in dimension 3+1). The link is a 3-sphere with an HS³-structure, singular along a graph or a knot `K`. The momentum is a representation of `π₁(S³ ∖ K)` in `SO₀(1,3)`, with the classes of the meridians given; the relations of Wirtinger are the law of conservation [H, N3]. What changes:
- there is no cyclic order to choose, the knot gives it; a knotted link is possible in principle, and no example is known in the notes (N1-Q1);
- there is no surface group, so no symplectic form on the whole space for this reason; compact hyperbolic cone-manifolds with angles `≤ 2π` along a closed link are rigid when the angles are given (Hodgson and Kerckhoff) [V: statement and angles not read here]. So the freedom, if any, would come from the surfaces at infinity: [C];
- the classification of the regions is not known, the proof of 2+1 following light rays on a surface.

---

## 8. What was found in the literature (2027-01-02)

Twelve searches, and the texts named « read » were opened at the passages used. « Not found » means not found in these searches.

| fact | found | status |
|---|---|---|
| twist flows | Goldman, Invent. Math. 85 (1986) 263–302, **read**: Theorems 4.3, 4.5; § 4 opens on closed surfaces | settles « to verify » of N4, N5 |
| the same with punctures | Deroin–Tholozan, § 3.1, **read**: « This generalizes to relative character varieties of surfaces with boundary (see for instance [Gol06]) » | [Gol06] not opened |
| symplectic form with given classes | Guruprasad, Huebschmann, Jeffrey, Weinstein, dg-ga/9510006, introduction **read** | the exact theorem for `PSL(2, ℝ)` not read |
| compact spaces of elliptic representations | Deroin–Tholozan, arXiv:1604.00330, Ann. Sci. ÉNS 52 (2019), **read**: Theorem 2 (every simple loop is elliptic or parabolic; compare S4), Theorem 4 (`ℂP^{n−3}`, volume); Maret, arXiv:2110.13896, **read**: Theorems A, B, C | these are our systems of outgoing particles with `Θ` given, seen in `𝓜` |
| the holonomy of collisions is a local homeomorphism | Barbot–Bonsante–Schlenker II, arXiv:1202.5753, **read**: Lemma 3.5, Theorem 3.3 | replaces « by Ehresmann–Thurston » in N3 |
| a collision does not determine what comes out | the same paper, § 2.2, **read**: « there is no way to predict how many particles will be produced by the collision, and in which direction they will propagate (except in the special case where only one particle is produced) » | **to be quoted in the chapter: the fact is known** |
| volumes of moduli of cone surfaces | Anagnostou–Norbury, arXiv:2212.13701; Anagnostou–Mullane–Norbury, arXiv:2310.13281 (polynomials in chambers, walls); Eberhardt–Turiaci, arXiv:2304.14948, **read** (2.47). Mirzakhani's polynomials with `L = iθ` are right for small angles only | N3's « extended to cone points » is to be restricted; `𝒮` is not one of these spaces |
| flat connections and 2+1 gravity | Meusburger–Schroers, gr-qc/0301108, abstract **read**: « the phase space is the moduli space of flat Poincaré group connections »; Matschull–Welling, gr-qc/9708054, for one particle (title only); 't Hooft, Comm. Math. Phys. 117 (1988) 685–700, for two (abstract only); Bais–Muller–Schroers, hep-th/0205021, abstract **read**: a scattering cross section by the quantum double | their phase space is for the Poincaré group, with positions; ours is the linear part only, the momenta at one event |
| particles with Feynman rules and momenta in a group | Freidel–Livine, hep-th/0502106, hep-th/0512113 | seen by title and abstract; « Haar measure » of N3 not verified |
| one hyperbolic metric for each position of the cone points | McOwen, Proc. AMS 103 (1988), closed surfaces; Hulin–Troyanov 1992, Heins 1962, seen through arXiv:2611.32644, appendix A, **read** | originals to be read for several points in a disc |
| a probability law for classical collisions by a symplectic volume | **not found** | we claim nothing; ask T. Barbot, J.-M. Schlenker or a specialist before writing that it is new |
| volume of `F_Θ` (§ 6.3) | **not found** as such | the continuation of Eberhardt–Turiaci is a remark |

---

## 9. The Lean: exactly what there is

**Strict.** `GX.EndsProjective.projective_isomorphism`, `same_invariants` (S3). `GX.AnnulusNormalForm.annulus_normal_form`, `GX.AnnulusIso.exists_iso_of_conj`, `exists_iso_of_angle`, `iso_suspension`. `GX.HypDegreeZero.isOpenDisk_of_surjective`. `GX.TurnTachyon.turn_tachyon`, `GX.SideLocal.Hyps.surjective_of_positiveGlue`. `GX.BlackHole.black_hole`, `whole_surface`; `GX.HoleHolonomy.table`; `GX.Thierry.thierry`. Two particles: `GX.GottHole.exists_iff`, `cosh_rap_eq`; into one: `GX.HSTri.HSTriangle.interaction`, `exists_angles_iff`. `GX.GTilde`, `GX.GTilde.angle`, `GX.GTilde.IsRotLift`.

**Scaffold, six files, 0 `sorry` in each, standard axioms by their headers** (not built again here; none read by the author).
| file | proved | not there |
|---|---|---|
| `PuncturedSphere` | in the model of a disc with `a` holes, the boundary is the product of the small loops (`GX.PunctDisc.cls_boundary`); two loops joined by an annulus are conjugate | that the group is free; that arcs in the cyclic order are those of the model |
| `TheoremM` | (M1), (M2), and (M3) for the holonomy, for any homomorphism: `GX.theoremM`, `theoremM_singular`; the sphere relation; the orientation: `m3_printed_fails` | lifts, angles, any HS-geometry. The discs and the annulus are data |
| `TheoremMTheta` | `Θ₋ = Θ₊` for every regular annulus of an HS-surface, `GX.DSAnnulus.theta_eq_of_regular`; same degree | now mostly covered by the strict `same_invariants`, which is for causal spheres; its graduation is the target `T-3p1-theta-graduate`, which waits for a ruling |
| `FunnelGTilde` | (F1)–(F4) **from (N) as a hypothesis** | (N) |
| `TheoremGEnds` | the types of `P_in` and the degrees, on `GX.TheoremGData`, with (N) as a field | (N) |
| `TheoremGOutcome` | `GX.types_of_pair`, without (N); `outcome_of_pair`; `TheoremGData.outcome`, `of_future` | (N) for general angles; the holonomy of the hole, which is strict elsewhere |
**Since then:** S4, 4.1 and § 3 step 1, for products in `G̃` and `SO₀(1,2)`: `GX/BBS/ScatterSubsystem`, `ScatterPairAngle`, `ScatterSubmersion`; `𝓜` for massive particles, as a topological manifold: `ScatterQuotient`.
The gluing of two discs, the twist, and a circle of collisions of two into two: `ScatterGlueDisc`, `ScatterGlue`, `ScatterTwist`, `ScatterTwistRigid`; collisions with the same momenta: `ScatterTwoTwo`. (N) when the circle has no fixed point: `ScatterProduct`. The disc of two particles, two into one, two into two: `ScatterPairCut`, `ScatterPairLeast`, `ScatterPairDouble`.
**Nowhere:** `𝒮` and `𝒟(θ)` as spaces, the count for the spheres, (N) when the circle has a fixed point, discs of three particles or more, any form or measure.

---

## 10. What should be formalized, in order of use

| # | target | statement | route | size |
|---|---|---|---|---|
| F1 | T-gx-scatter-subsystem | In `G̃`: if `f = δ^{−k} P̃₁ ⋯ P̃_k g`, `P̃_i x < δx` and `x < f x` for every `x`, then `x < g x` for every `x`. If also `g x < δ x`, then `g` is elliptic, of angle in `]0, 2π[` | the five lines of S4; `GTilde.angle` | small |
| F2 | T-gx-scatter-pair-angle | For turns of angles `2β₁`, `2β₂` around points at distance `η`: `δ^{−1}R̃R̃` is elliptic of angle `Θ`, `cos(Θ/2) = Δ`, when `Δ < 1`, `β₁ + β₂ > π`; hyperbolic with a fixed point when `Δ > 1`; parabolic with a fixed point when `Δ = 1` | matrices of `SL(2, ℝ)`; the lift by continuity in `η` from `η = 0` | 1 |
| F3 | T-gx-scatter-submersion | The map `(ℍ²)^N → SO₀(1,2)`, product of turns of given angles not in `2πℤ`, is a submersion where the centres are not all equal; the action of `SO₀(1,2)` there is free and proper. Hence the count `2N − 6`, first as « the differential is onto » and « the stabiliser is trivial » | § 3, step 1: linear algebra only. The quotient manifold is not needed | 1 or 2 |
| F4 | T-gx-scatter-glue | Let `D₋`, `D₊` be a past and a future disc whose circles have conjugate lifted holonomies without fixed point, and `h` a projective isomorphism. There is a causal HS-sphere in situation 1 made of them, whose leaves of the first family induce `h` | the strip modulo `f`; collars of a circle from the hyperbolic side (files `GX/BBS/SurgeryKey.lean`, `AnnulusCollar.lean`) | 2 or 3, the largest |
| F5 | T-gx-scatter-twist | Two such spheres are isomorphic iff the `h` differ by isometries of the discs; the `h` form a torsor under `ℝ/Θℤ` | `projective_isomorphism`, centraliser of an elliptic element of `G̃` | 1 or 2, after F4 |
| F6 | T-gx-scatter-two-two | For `β₁ + β₂ > π + Θ/2`, `β′₁ + β′₂ > π + Θ/2`: a family of causal spheres `Σ_s`, `s ∈ ℝ/Θℤ`, with the same past disc (two particles) and the same future disc, two by two not isomorphic (with named particles). **It is the theorem « the incoming particles do not determine what comes out ».** Corollary: if `2π ∉ Θℤ`, two of them have the same holonomy | F2, F4, F5; the discs are halves of the doubles of `GX.HSTri` | 2 |
| F7 | T-gx-scatter-pair-double | Every disc with two particles is the double of 4.1 | by the re-cut at a cone point, [L] `GX.HypDegreeZero`, `HSConeRecutCircle`, in place of the quoted uniqueness; or the two half-lines, which never meet because `f x > x` | 2 |
| F8 | T-gx-scatter-product | `f = δ^{1−a} P̃₁ ⋯ P̃_a` for a disc (N), at least for `a = 2`, then by induction on the re-cuts | each re-cut composes `f` with one turn (used in `types_of_pair`) | 2 or 3 |
| F9 | move to strict | `types_of_pair`, `outcome_of_pair`, `theoremM`, with the author's reading | none | small |

F1, F2, F3 are independent and can start now. F3 removes « by hand » from the count at the level of momenta; F4 to F6 from the sentence of the introduction. The form, the measure and the volumes should stay quoted.
*Cheapest honest version of the chapter:* S1 to S5, § 3, 4.1 to 4.3 with F1 to F6; § 6 as « to go further », quoted.

---

## 11. The story, the traps, the pictures

**The question.** The classification says which kinds of collisions exist. How many are there of each kind, and does what comes in decide what comes out?
**What surprises.** The answer for two particles into two is one circle, and its length is the total angle, not `2π`. The law of conservation is an equality of real numbers, and the holonomy knows it only modulo `2π`. Inside a system slower than light, no part is faster than light. A heavy particle can break alone.
**What a naive reader would believe wrongly.** That momenta determine the collision (S6). That the scattering space is the space of representations. That masses add up: `M > Σ m`. That the measure chooses the number of particles. That « the angle of the pair 4, 5 » is defined (4.4).

**Order proposed.** 1. Two discs and their circles; the law (S2, S3). 2. Two particles: one formula (4.1), with the example of 270° and the golden ratio. 3. Two discs and one angle (S5); two into two. 4. The count (§ 3); the subsystems (S4). 5. What the holonomy does not see (S6). 6. To go further: the measure, and the author's question (§ 6). Exercises: `N = 2`; a particle alone breaks iff `Σ m′ < m`; the case `Θ = 2π/3`, where a twist by `2π` changes nothing; the submersion for tachyons.

**Pictures.** The disc of two particles as a double, with the two half-lines continued to `c`. Two discs, the strip between them, and the gluing which turns. The circle of outcomes of length 144°, with the two outgoing directions. The surface `F_Θ`: the three places where two particles meet.

## 12. What the notes say wrongly, or too fast

- N3 (b): « Teichmüller-type component », « Weil–Petersson »: no, see S6, 4. « Mirzakhani's volume polynomials, extended to cone points »: for small angles only.
- N4 (M1): the lifted product needs the factor `δ^{1−a}` (N9 says it). N4 (M3): `hol(C₋) = hol(C₊)` needs the orientation of S3. N4, Conjecture G: « elliptic or parabolic » is « elliptic », with at least one particle (N75).
- N4, 2 → 2: right, with the normalisation of 6.2. « The pairs form exactly one orbit »: right, by 4.1.
- N5, 2 → 3: the period `Φ₄₅` and the law `Φ₄₅ dΦ₄₅` are wrong on the whole interval (4.4); the gravitational correction is then another one (6.4). The interval itself is right.
- N5, « T is a disc carrying one future BTZ-like singularity […] or T ends at an extreme one », in the hyperbolic row: without tachyon only the first (N75, [L] `table`).
- N11: right, checked again in the computation of § 6.4.

**Open, in this dossier.** The topology of `𝒮^m` and the proper action (§ 3). Uniqueness of the metric on a disc with several points, to be read in the original. Strictness in the range of `Θ` for `a ≥ 3` without quotation. The area of `F_Θ`: a proof. Finite total measure for `b ≥ 4`. Collisions with a tachyon between the two discs.
