---
id: 1314
title: To compile a graduated copy of a scaffold file outside the package
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-stablecausal-full. Make a directory with GX/Lorentz as real directories and symlinks to all the oleans of .lake/build/lib/lean/GX in them, put it first in LEAN_PATH (absolute paths), run the lean of the toolchain from the directory of the copy, with -o into the tree. No lake build, no write in the package; two files that import each other's graduated names can be checked in order. Two ChartedSpace structures with equal atlases whose chartAt is an Exists.choose are equal: generalise the atlas and use rfl (GX.ExponentAtlas.smoothStructureB_printed).
