---
id: 1455
title: A whole ℍ² in the double of a triangle, a hole without the hypothesis « not onto », and the past of the vertex as a chart: GX.PhotonPair.PhotonTriangle
kind: pattern
created: 2026-12-29
---
Found by T-bbs-photon-pair-hole. GX/BBS/PhotonPairHole.lean. (1) To show that a region of the double of a triangle is a whole ℍ², look at one side chart: if the half-plane beyond a side is in the triangle (half_plane), the side chart across it maps the region onto ℍ²₋ (hypChart, isIso_hypChart); its inverse is injective on the closed disc (injOn_closure) and gives the hyperbolic-side pair with D = id (circ_pair). (2) Then GX.BlackHole.Example fails for every choice (neg_example): the hole comes from GX.Thierry.thierry with sTwo = ∅, then situations_described. (3) A chart of an HS-surface with time-like values lifts to a cone chart into X_κ for any lifted structure: normalise by the mass −Q of the lift, which does not depend on the chart (exists_mass, lift_near, exists_past_chart). (4) TRAP: e(ℍ²₋) is the past of p₀ in the part x₀ > −1 only (GX.kE); in the quadric AdS₃ the past of a point is everything. (5) GX.BTZExtension.exists_extension takes any e(Σ) with a future BTZ-like ray: cut, isClosed_cut and isConnected_compl_rayFrom do not depend on the triangle.
