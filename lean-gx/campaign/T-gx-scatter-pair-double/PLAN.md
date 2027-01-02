# T-gx-scatter-pair-double: the route

**Choice: the re-cut at the cone points**, with one new idea which removes all explicit geometry, and without writing any disc as a double.
The other two routes are longer: uniqueness of a metric needs conformal uniformization and a maximum principle (neither is in mathlib nor here); the two half-lines
need that geodesics from the two particles never meet, a Gauss-Bonnet argument.

What the library has: the first cone point seen from a photon `p` (`GX.HypFirstCone.first_cone`), the re-cut there (`GX.ConeRecut`), the effect on the
development of the circle (`GX.ConeRecutCircle`: the holonomy `f` becomes `ρ f`, `ρ` a turn of `2π − θ` about the cone point), and the end of the process, a
disc without cone point is `ℍ²` (`GX.HypExpDisc.exp_disc`).

Steps, for a disc with two particles and an elliptic circle, `f = R̃(Θ)` of centre `c`.
1. After the two re-cuts the holonomy is `δ`. So `f = δ^{1−a} P̃₁ ⋯ P̃_a` for any number `a` of particles: this is T-gx-scatter-product, and it comes first.
2. Choose the photon `p` for which the first cone point `X` has the least gauge. Then `X` is on the ray from `c` to `p`. By step 1 the distance `cX` is a
   function of `Θ` and of the two angles. So the first sector has a position which depends on the three angles only.
3. After this re-cut there is one particle, and its position is the centre of the new holonomy: it depends on the three angles too.
4. Two discs with the same three angles: both become `ℍ²` by the same two re-cuts, so they are isomorphic, and the isomorphism extends to the circles.
5. Which particle is first? For the disc of a triangle, both are: the edge from the vertex `Θ` to each particle is such a ray. So the names are kept.
6. Hence: every such disc is the one of the triangle of half-angles `Θ/2, β₁, β₂`; two into one; two into two.
The hyperbolic circle (the hole): `D` is not onto, and the re-cuts do not end at `ℍ²`. Not by this route.
