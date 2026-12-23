set -euo pipefail
cd /home/maxbrain/Dropbox/LeanArticles/lean-lorentz
export MATHLIB_NO_CACHE_ON_UPDATE=1
find .lake/packages/mathlib/.lake/build/lib -name '*.olean' | wc -l
sed -i 's/90ad9f2f74b8d12cd8a24e98bbc8d21909d15582/9a31365b094f83ca38fd9dd9e20ea5c309dfb9d3/' lakefile.toml
grep -n 'rev = ' lakefile.toml
flock /tmp/lean-lorentz.build.lock lake update Causal 2>&1
diff /tmp/lor-manifest.before lake-manifest.json || true
find .lake/packages/mathlib/.lake/build/lib -name '*.olean' | wc -l
git -C .lake/packages/Causal log -1 --format=%H
git -C .lake/packages/mathlib log -1 --format=%H
cat lean-toolchain
