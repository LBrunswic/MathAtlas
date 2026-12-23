---
id: 1206
title: On a surface without de Sitter part every photon is cuspidal, so « no photon of degree ≥ 4 » need not be assumed: BigBangFuture.hasType_cuspidal_of_dsPart_eq_empty, noHighDegree_of_dsPart_eq_empty
kind: pattern
created: 2026-12-23
---
Found by T-bbs-big-bang-future. GX/BBS/BigBangFuture.lean. A light-like circle of any type but the cuspidal one has a developed direction w with B(p, w) > 0 (exists_photonB_pos: extreme BTZ-like by PhotonSides.photonB_pos_of_extremeBTZ; degree ≥ 1 and trivial holonomy because D is onto, IsLiftedDev.range_eq_univ), and in the light chart of PhotonSides.exists_lightChart_of_isApexLink the points at a small height over w are in dS²(Σ) (LightChart.mem_dsPart_iff). So GX.Thierry.bigBang_picture applies to every Big Bang, and BigBangFuture.parts gives ℍ²(Σ), the photons, their sign and dS²(Σ) at once.
