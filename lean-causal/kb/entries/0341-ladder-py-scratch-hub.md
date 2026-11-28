---
id: 0341
title: Develop tools/ladder.py in a scratch hub with real copies, not symlinks
kind: pitfall
created: 2026-11-28
---
`tools/ladder.py` resolves `ROOT` from `__file__`, so a copy elsewhere reads the wrong tree. To develop it in a copy (while another agent runs `check` on the live file), build a scratch hub in /tmp whose `tools/` and `tests/` hold real copies, with `programme`, `lean-causal` and `papers` symlinked: Python resolves a script's symlink for `sys.path[0]`, so `breakages.py` beside a symlinked copy imports the wrong `ladder.py`. `lean_names` and `lean_index` bind `LEAN_ROOT` as a default argument at definition time, so patching the module's constants does not move them. Install by one atomic rename after checking the live file is unchanged (T-tac-ladder-dual-key, T-tool-ladder-edge-consequences). Related: `tools/selftest.py` takes no `--help`; any invocation runs every gate's fixture.

In the scratch hub, `tests.test_roadmap.test_the_shipped_roadmap_passes` fails ("done without an existing commit"), because `roadmap.check` runs `git cat-file -e` on ROOT and the scratch has no `.git`: run test_roadmap in the live tree (it imports nothing under development); do not symlink `.git` into /tmp (T-tool-ladder-dual-coverage).
