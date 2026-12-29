---
id: 1466
title: The type of a light-like line of degree 0: one link is cuspidal, the antipodal one extreme BTZ-like; state HasLineType, and get « no past » from it
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-wedge-chart. GX/BBS/AdSExtremeSingular.lean. A point of a line has a link at each of its two directions. For a light-like line of degree 0 one is on ∂ℍ²₊ and the other on ∂ℍ²₋, and LinkType.antipode exchanges .cuspidal true with .extremeBTZ false, and .extremeBTZ true with .cuspidal false. So « every link is .extremeBTZ false » is false at a line that is extreme BTZ-like past; what holds is HasLineType x (.extremeBTZ false), and that every link has type .extremeBTZ false or .cuspidal true (IsSingLinePointVia.linkType_eq_or_antipode). The sets do not depend on the choice: L = i⁺(L), i⁻(L) = ∅ for both. With the line type, HasLineType.hasNoFuture_iff (GX/BBS/ClassisingPrinted.lean) gives at once whether the point has a future and a past: extreme past, a future and no past; extreme future, the reverse; Misner, neither.
