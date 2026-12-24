---
id: 1231
title: exists_tracks and exists_slabMap of SlicePushOff hide their formulas; to pass to a limit use SlicePushOffSeq.tracks_chain, with trackLen and trackPos
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-slice-pushoff-noncompact. GX/Lorentz/SlicePushOffNoncompact.lean. The existential form of IsPushChain.exists_tracks says nothing of the tracks of a longer chain. With explicit formulas the tracks of two chains agree at a point that the later pushes do not move (IsPushRoom.trackLen_eq, trackPos_eq). SlicePushOffSeq.exists_slabMap is for any two homeomorphisms with tracks (HasTracks).
