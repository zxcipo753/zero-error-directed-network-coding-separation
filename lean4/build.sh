#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
[[ $(uname -s) == Linux && -n ${SSH_CONNECTION:-} ]] || exit 2
export LEAN_NUM_THREADS=6 RAYON_NUM_THREADS=6 LAKE_JOBS=6
export PATH="$HOME/.elan/bin:$PATH"
export PATH="$(lean -j 6 --print-prefix)/bin:$PATH"
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == 56a005855ea17e0b0958f73ec801ae140b0a1679 ]]
[[ $(lean -j 6 --version) == *"version 4.35.0,"* ]]
mkdir -p .prior
prev=$(mktemp -d .prior/run.XXXXXXXX)
for obj in .lake/build logs L275.ndjson L275.ndjson.xz; do
  if [[ -e "$obj" ]]; then mv -- "$obj" "$prev/"; fi
done
mkdir logs
{
  lean -j 6 --version
  lake --version
  git -C .lake/packages/mathlib rev-parse HEAD
  for b in lean lake leanchecker leanchecker-paranoid leanexport nanoda_bin; do
    sha256sum "$(command -v "$b")" | sed 's@  .*/@  @'
  done
} > logs/environment.log
sha256sum L275{.lean,/*.lean} ZeroErrorNetCoding93{.lean,/*.lean} lakefile.toml lean-toolchain lake-manifest.json build.sh > logs/library.sha256
lake --wfail build > logs/build.log 2>&1 || { tail -40 logs/build.log; exit 1; }
sha256sum -c logs/library.sha256
tail -1 logs/build.log
