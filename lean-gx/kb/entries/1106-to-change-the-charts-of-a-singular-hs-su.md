---
id: 1106
title: To change the charts of a singular HS-surface on a set, put the arc to remove in the singular set, then restrict: ConeRecut.exists_recut
kind: pattern
created: 2026-12-23
---
Found by T-bbs-cone-recut. exists_recut builds a SingularHSStructure on M whose singular set contains the compact arc K; restrictTo Kᶜ comes last, so chart changes are checked on M and not on a subtype. A chart defined by cases comes from exists_chart_of_map_nhds: injective on an open set, with map f (𝓝 m) = 𝓝 (f m) at each point; prove this through a parametrisation (map_nhds_of_param). Parts and links pass through an HS-isomorphism by regPiece_iff_of_isIso, singPiece_iff_of_isIso, isApexLink_iff_of_isIso.
