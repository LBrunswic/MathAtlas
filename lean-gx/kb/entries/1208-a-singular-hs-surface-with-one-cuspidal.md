---
id: 1208
title: A singular HS-surface with one cuspidal point and one hyperbolic region: the region next to p̄ in 𝔢(L), with p̄ added (BigBangFuture.exists_cuspidal_instance)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-big-bang-future. GX/BBS/BigBangFuture.lean. Restrict 𝔢(L), L cuspidal, to the open set H ∪ {p̄} of PhotonSides.exists_cuspidal_punctured. The parts of a restriction are read directly: a regular point by subtypeRestr, the links by IsApexLink.of_isIso with isIso_restrictTo. The open set is paracompact because BiSusp L is second countable and compact (suspHomeomorph), so exists_lifted applies. By hand it is an open disc, not a sphere: a closed Big Bang with a cuspidal point is not in the library.
