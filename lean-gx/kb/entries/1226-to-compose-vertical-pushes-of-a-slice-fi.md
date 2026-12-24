---
id: 1226
title: To compose vertical pushes of a slice, fix the boxes first: SlicePush.exists_isPushBox, the bundled PushBox, then SlicePushOff.Admissible.exists_amplitude and exists_amplitudes
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-slice-pushoff. GX/Lorentz/PushBox.lean, GX/Lorentz/SlicePushOff.lean. A box is one push h r with compact support K, given in a static chart by (t, y) ↦ (t + rβ(y), y) on its core G, and with an amplitude for EVERY space-like surface of record S such that S ∩ K ⊆ G; the amplitude depends on S. Admissible is that condition for the first n boxes at once, and every small push of one box keeps it, so the amplitudes are chosen one after the other. For a box in a chart of your choice: exists_isPushBox_of_graph; exists_isPushBox and exists_slicePushOff hide the base of the chart, known only as a geodesic space.
