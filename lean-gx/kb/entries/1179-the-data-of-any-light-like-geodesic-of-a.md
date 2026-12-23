---
id: 1179
title: The data of any light-like geodesic of ũAdS₃: GX.IsAdsPhotonData, proved at the geodesic of record, then .image
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-photon-data. GX/BBS/AdSPhotonData.lean. GX.isAdsLightlikeGeod_iff_exists_lift gives a lift φ of some g in kGroup (−1) 2 with φ(c̃) = c, and GX.IsAdsPhotonData.image carries (c̃, Q_a, U_s) to (c, g Q_a, φ U_s φ⁻¹); GX.IsAdsLightlikeGeod.exists_data is the result. At c̃ compute with n = t − y₁ (GX.adsPhotonN), the slope a = y₂/n (GX.adsPhotonSlope) and the coordinates (x₀, n, a) of E = I⁺(c̃) ∩ I⁻(c̃₊) (GX.adsPhotonLift_spec, GX.adsPhotonLift_coord). The lift through z of the line {π z + s v} is GX.adsNullLine z v (GX.adsNullLine_spec). Caution: « the isometries fixing c pointwise » are the U_s only among the lifts of elements of kGroup, which preserve orientation and time orientation. Over y₂ ↦ −y₂ there is an isometry that also fixes c̃ and c̃₊ pointwise, and composed with some U_s it exchanges two given half-planes; so « the only isometry carrying P₁ onto P₂ » needs the group in its statement.
