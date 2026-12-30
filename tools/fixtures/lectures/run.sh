#!/usr/bin/env bash
# A statement of the notes which names a Lean theorem that does not exist must fail.
set -u
T=$(mktemp -d); cp "$LEANARTICLES_HUB"/lectures/ett/*.tex "$LEANARTICLES_HUB/lectures/ett/lecture.toml" "$T/"
# the first name of the chapter, whatever it is: the notes change
sed -i '0,/\\lean{[^},]*/s//\\lean{Causal.eq_of_wishful_thinking/' "$T/01-causalities.tex"
python3 "$LEANARTICLES_HUB/tools/lecture.py" check "$T"; s=$?
rm -rf "$T"; exit $s
