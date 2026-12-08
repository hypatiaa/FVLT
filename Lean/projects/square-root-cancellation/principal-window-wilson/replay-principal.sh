#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

reference=${1:-"$HOME/skel_allchi_compose_20261127"}
audit_mode=${2:-}
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
export LEAN_PATH="$PWD/artifacts:$(tr -d '\n\r' < "$reference/leanpath.txt")"

lean --version
sha256sum src/{WilsonMechanism,FixedCharacterBand,PrincipalHost,PrincipalBand}.lean ScopedWilsonAudit.lean
for module in FixedCharacterBand PrincipalHost PrincipalBand; do
    printf 'Building %s against the Wilson proof variant\n' "$module"
    lean -j1 --trust=0 --tstack=400000 --root=src -DwarningAsError=true -t0 \
        -o "artifacts/$module.olean" "src/$module.lean"
    printf 'Kernel compile PASS %s\n' "$module"
done

lean -j1 --trust=0 --tstack=400000 -DwarningAsError=true --run ScopedWilsonAudit.lean
if [[ "$audit_mode" == --fresh ]]; then
    lean -j1 --trust=0 --tstack=400000 -DwarningAsError=true --run WilsonPathAudit.lean fresh
fi
