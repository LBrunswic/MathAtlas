---
id: 0849
title: To get a degree-0 circle of a prescribed type at p in dS2, run Misner's construction throu
kind: pattern
created: 2026-12-04
---
Found by T-bbs-btz-hs-sphere. To get a degree-0 circle of a prescribed type at p in dS2, run Misner's construction through a lift of a direction of the wanted image (GX.exists_isLiftedDev_mem_image) and let IsLiftedDev.spacelike_degree_zero pick the image; no covering-space argument for ontoness is needed.

After T-bbs-btz-hs-sphere, the SCOPE (a) of GX/BBS/HSClassification.lean, which lists the BTZ-like types as not known to occur, is out of date for the two BTZ-like types of degree 0: GX/BBS/HSBTZSphere.lean builds both. The cuspidal and extreme BTZ-like types are still not built. A later docstring cleanup should say so.
