---
id: 1359
title: To compile a graduation copy of scaffold files that import each other
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-ends. In a scratch directory, cp -rs the built GX (.lake/build/lib/lean/GX and GX.olean) to out/, put out/ first in LEAN_PATH, and for each renamed file, in order of import, lean -R src -DwarningAsError=true -o out/GX/…/File.olean src/GX/…/File.lean. A second directory with only the new files does not do: Lean takes the package GX from the first path that has it.
