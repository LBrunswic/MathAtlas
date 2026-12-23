---
id: 1109
title: After GXScaffold → GX a name brought by `open GX.Foo (bar)` loses against an existing GX.bar
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hyp-first-cone. Inside `namespace GX.X` the declaration GX.bar is found before the opened GX.Foo.bar, and nothing says that there were two: `isOpen_horoball`, opened from GX.HypComplete, became the GX.isOpen_horoball of GX/Hyperbolic/Plane.lean, and the error is a type mismatch on the first argument. In `namespace GXScaffold.X` the same text compiles. Write HypComplete.isOpen_horoball, and compile the renamed copy before the graduation. See also 1011.
