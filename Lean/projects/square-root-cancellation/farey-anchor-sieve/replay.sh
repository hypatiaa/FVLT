#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 3 ]; then
  echo "Usage: bash replay.sh COMPOSITE_SOURCE_DIR PRINCIPAL_BUILD_DIR ALPOGE_LEANPATH_FILE" >&2
  exit 2
fi

source_dir=$(cd "$(dirname "$0")" && pwd)
composite_dir=$(cd "$1" && pwd)
principal_dir=$(cd "$2" && pwd)
upstream_path=$(tr -d '\n\r' < "$3")
replay_dir=$(mktemp -d "${TMPDIR:-/tmp}/fvlt-farey-anchor-replay.XXXXXX")
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
export LEAN_PATH="$replay_dir:$principal_dir:$upstream_path"
cd "$replay_dir"

predecessors=(TwistedCount CompositeTransform CompositeSectors CompositeEnergy CompositeTwists FareyBlock ConductorSupport)
modules=(FareyAnchorAnalytic FareyAnchorSummation FareyAnchorTwist FareyAnchorReindex
  FiniteConductorSectors PrimitiveSievePrefix PrimitivePolyaVinogradov PrincipalMertensAdapter
  FareyResidueWeight FareyResidueGrowth FareyAnchorConstants FareyAnchorJoin FareyAnchorGrowth
  PrincipalFareyAnchor)
audits=(FareyAnchorArithmeticAudit FareyAnchorTransferAudit)

for module in "${predecessors[@]}"; do
  if [ "$module" = CompositeEnergy ]; then
    cp "$source_dir/port433/$module.lean" .
  else
    cp "$composite_dir/$module.lean" .
  fi
done
for module in "${modules[@]}" "${audits[@]}"; do
  cp "$source_dir/$module.lean" .
done

lean --version
sha256sum ./*.lean
for module in "${predecessors[@]}" "${modules[@]}"; do
  lean -j1 --tstack=400000 -t0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
for module in "${audits[@]}"; do
  lean -j1 -DwarningAsError=true "$module.lean"
done
for module in "${modules[@]}"; do
  leanchecker "$module"
done
printf 'Farey anchors compile and kernel replay PASS\nOutput: %s\n' "$replay_dir"
