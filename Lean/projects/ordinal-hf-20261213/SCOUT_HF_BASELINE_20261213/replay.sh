#!/usr/bin/env bash
set -euo pipefail
umask 077
src="$HOME/prime-hierarchy-extension-20261213"
envdir="$HOME/oai_matmul_audit_20261125/clean"
pkgs="$envdir/.lake/packages"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH"
export LEAN_NUM_THREADS=1
work=$(mktemp -d /tmp/discipline-hf-independent.XXXXXXXX)
echo "$work"
mkdir -p "$work"/{source,audit,build}
export TMPDIR="$work/build"
audit="$work/audit"
snapshot() {
  (cd "$1"; find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum)
}
snapshot "$src" > "$audit/before.sha256"
cp -a "$src/." "$work/source/"
snapshot "$work/source" > "$audit/snapshot.sha256"
cmp "$audit/before.sha256" "$audit/snapshot.sha256"
cd "$work/source"
test -z "$(find . -type l -print -quit)"
test "$(git -C "$pkgs/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
test "$(cat "$envdir/lean-toolchain")" = leanprover/lean4:v4.34.1
cp "$envdir"/{lean-toolchain,lake-manifest.json,lakefile.lean} "$audit/"
export LEAN_PATH=""
for p in "$pkgs"/*; do
  if [[ -d "$p/.lake/build/lib/lean" ]]; then
    export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$p/.lake/build/lib/lean"
  fi
done
{
  date -u
  hostname
  lean --version
  echo "Source: $src"
  echo "Isolation: $work"
  echo "Dependency roots: $LEAN_PATH"
  for p in "$pkgs"/*; do
    echo "$(basename "$p") $(git -C "$p" rev-parse HEAD)"
  done
  echo "Git working tree status: source directory and host wrapper are not repositories"
  echo "Files in snapshot $(wc -l < "$audit/before.sha256")"
  echo "FVLT modules $(find FVLT -name '*.lean' -type f | wc -l)"
  echo "Probe.lean in source $(find . -name Probe.lean | wc -l)"
} | tee "$audit/environment.txt"
if grep -nE '\b(sorry|admit)\b|^[[:blank:]]*axiom\b' FVLT/*.lean Audit*.lean > "$audit/scan.txt"; then
  cat "$audit/scan.txt"
  exit 1
fi
nice -n 5 bash verify_extension.sh > "$audit/fresh.log" 2>&1 || { tail -35 "$audit/fresh.log"; exit 1; }
out=$(sed -n 's/^Build directory //p' "$audit/fresh.log")
test -d "$out"
cp "$out"/{expected-*,observed-*,audit*.log} "$audit/"
snapshot "$src" > "$audit/after.sha256"
snapshot "$work/source" > "$audit/snapshot-post.sha256"
diff -u "$audit/before.sha256" "$audit/after.sha256" > "$audit/source.diff" || true
cmp "$audit/snapshot.sha256" "$audit/snapshot-post.sha256"
diff -u <(sed -E 's/^Build directory .+/Build directory TMP/' extension-verify.log) <(sed -E 's/^Build directory .+/Build directory TMP/' "$audit/fresh.log") > "$audit/receipt.diff" || true
{
  date -u
  grep '^PASS ' "$audit/fresh.log"
  echo "Source changes in original $(wc -l < "$audit/source.diff") diff lines"
  echo "Receipt differences after build path normalization $(wc -l < "$audit/receipt.diff") diff lines"
  echo "Replayed modules $(grep -c '^PASS FVLT\.' "$audit/fresh.log")"
  echo "Private output directory $out"
} | tee "$audit/result.txt"
cp -a FVLT *.lean SHA256SUMS verify_extension.sh verify.sh EXTENSION.md README.md extension-verify.log "$audit/"
(cd "$audit"; find . -type f ! -name audit-files.sha256 -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > audit-files.sha256)
