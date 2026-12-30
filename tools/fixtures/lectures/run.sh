#!/usr/bin/env bash
# A statement of the notes which names a Lean theorem that does not exist must fail.
set -u
T=$(mktemp -d); cp "$LEANARTICLES_HUB"/lectures/ett/*.tex "$LEANARTICLES_HUB/lectures/ett/lecture.toml" "$T/"
sed -i 's/Causal\.Causality\.eq_of_agreeOn_nhds/Causal.eq_of_wishful_thinking/' "$T/01-causalities.tex"
python3 "$LEANARTICLES_HUB/tools/lecture.py" check "$T"; s=$?
rm -rf "$T"; exit $s
