---
id: 1129
title: The type of a space-like link fixes its sign in both conventions: read the signs of every local model from linkType
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-tachyon-singular. The Bool of LinkType.spacelike s k is the literal sign. HasType.isSpacelikeNegative.not_isPositive and HasType.spacelike_false_isPositiveGlue turn C.HasType (.spacelike false k) into ¬ IsPositive and IsPositiveGlue. HasLineClass.unique gives the antipodal class of every link of a point, and antiClass (.spacelike s k) has one element (GX.antiClass_spacelike), so the signs found in one chart are those of all (GX.signs_adsTachyonLine, GX/BBS/AdSTachyonSingular.lean). No transfer of holonomies is needed.
