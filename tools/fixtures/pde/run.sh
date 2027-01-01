#!/usr/bin/env bash
# `tools/pde_atlas.py check --dir` must fail on each breakage of pde_breakages.py (one at least per
# rule), each applied to a copy of programme/pde in a temporary directory, never in the tree. The
# unbroken copy must pass first (else the fixture proves nothing: exit 0). Exit non-zero only if every
# breakage fails the check with exit 1 (a traceback has no summary line: it is not a violation).
# Each check reads the two Lean libraries (2 s), so they run six at a time.
set -u
set -o pipefail
H="${LEANARTICLES_HUB:-$(cd "$(dirname "$0")/../../.." && pwd)}"
F="$H/tools/fixtures/pde/pde_breakages.py"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir "$T/base"
cp "$H"/programme/pde/{atlas.toml,QUESTIONS.md,SOURCES.md} "$T/base/" || { echo "pde fixture: a file is absent"; exit 0; }
python3 -B "$H/tools/pde_atlas.py" check --dir "$T/base" > "$T/base.out" \
  || { echo "pde fixture: the unbroken copy fails: $(tail -n 1 "$T/base.out")"; exit 0; }
names=$(python3 -B "$F" --list) && [ -n "$names" ] || { echo "pde fixture: no breakage list"; exit 0; }
k=0
for n in $names; do
  python3 -B "$F" "$T/base" "$n" "$T/$n" || { echo "pde fixture: breakage $n not built"; exit 0; }
  { python3 -B "$H/tools/pde_atlas.py" check --dir "$T/$n" > "$T/$n.out" 2>&1; echo $? > "$T/$n.code"; } &
  k=$((k + 1)); [ $((k % 6)) -eq 0 ] && wait
done
wait
passed=0
for n in $names; do
  if [ "$(cat "$T/$n.code")" = 1 ] && tail -n 1 "$T/$n.out" | grep -q '^pde_atlas: .*violation(s)$'; then
    echo "pde fixture: $n -> $(head -n 1 "$T/$n.out")"
  else
    echo "pde fixture: $n PASSED the check: $(tail -n 1 "$T/$n.out")"; passed=$((passed + 1))
  fi
done
[ "$passed" -eq 0 ] && { echo "pde fixture: every breakage fails the check"; exit 1; }
exit 0
