---
id: 0941
title: GX.isClosed_connectedComponentIn_of_isClosed lives in GX.BTZ.LocalModel (imports Causal); 
kind: pattern
created: 2026-12-04
---
Found by T-bbs-photon-regular-local. GX.isClosed_connectedComponentIn_of_isClosed lives in GX.BTZ.LocalModel (imports Causal); HSPhotonRegular repeats it as GX.connectedComponentIn_isClosed_of_isClosed to stay Causal-free.

Audit of T-bbs-photon-regular-local: GX.connectedComponentIn_isClosed_of_isClosed (HSPhotonRegular) duplicates GX.isClosed_connectedComponentIn_of_isClosed (GX/BTZ/LocalModel.lean). The BBS file cannot import LocalModel without pulling Causal.* into GX/BBS (DEC-33). A later cleanup may move the lemma into a light common GX module.
