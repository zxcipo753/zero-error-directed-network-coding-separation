#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ $(uname -s) == Linux && -n ${SSH_CONNECTION:-} ]] || exit 2
export LEAN_NUM_THREADS=6 LAKE_JOBS=6 RAYON_NUM_THREADS=6
export PATH="$HOME/.elan/bin:$PATH"
export PATH="$(lean -j 6 --print-prefix)/bin:$PATH"
sha256sum -c logs/library.sha256
sha256sum Audit.lean Statements.lean nanoda_config.json audit.sh > logs/drivers.sha256
for file in Audit Statements; do
  lake env lean -j 6 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$file.lean" > "logs/$file.log" 2>&1 || {
    grep -A 6 'error' "logs/$file.log" | head -40
    exit 1
  }
done
awk '/^DECL / { print $5 }' logs/Audit.log | LC_ALL=C sort -u > logs/roots.txt
test -s logs/roots.txt
wc -l logs/roots.txt
modules=(L275 L275.{Finite,Entropy,Additivity,JointModel,Refinements} ZeroErrorNetCoding93 ZeroErrorNetCoding93.{SpecDefs,SpecGate,GraphModel,ZeroErrorConverse,VanishingCode,GF8Field,BinaryCodes,EqualRateUnitEdge,HelperEdge,MainTheorem})
lake env leanchecker --verbose "${modules[@]}" > logs/leanchecker.log 2>&1 || { tail -40 logs/leanchecker.log; exit 1; }
for m in "${modules[@]}"; do grep -Fxq "replaying $m" logs/leanchecker.log || { echo "missing $m"; exit 1; }; done
echo "All ${#modules[@]} modules replayed"
mapfile -t roots < logs/roots.txt
lake env leanexport L275 -- "${roots[@]}" > L275.ndjson 2>logs/export.stderr
test ! -s logs/export.stderr
head -1 L275.ndjson > logs/export-meta.json
chmod 444 L275.ndjson
sha256sum L275.ndjson > logs/raw.sha256
lake env leanchecker-paranoid --from-export L275.ndjson > logs/paranoid.log 2>&1
grep 'kernel accepts' logs/paranoid.log
sha256sum -c logs/raw.sha256
nanoda_bin nanoda_config.json > logs/nanoda.log 2>&1
grep 'with no errors' logs/nanoda.log
sha256sum -c logs/raw.sha256
xz -T6 -1 -c L275.ndjson > L275.ndjson.xz
sha256sum L275.ndjson.xz > logs/compressed.sha256
xz -dc L275.ndjson.xz | sha256sum | cut -d' ' -f1 | diff - <(cut -d' ' -f1 logs/raw.sha256)
sha256sum -c logs/library.sha256 logs/drivers.sha256 logs/compressed.sha256 logs/raw.sha256 > logs/integrity.log
echo "Exact decompression verified" >> logs/integrity.log
