#!/usr/bin/env bash
# Compile identical common sources and old interfaces with only old dependencies.
set -euo pipefail
if [[ $# != 1 ]]; then
  echo 'Usage: bash Audit/check-old.sh OLD_CHECKOUT' >&2
  exit 2
fi
audit_root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
old_root=$(cd -- "$1" && pwd -P)
[[ $(git -C "$old_root" rev-parse HEAD) == 90deec44cd0b28f7cd6a25d7ed8a9566c8c10a86 ]]
git -C "$old_root" diff --quiet HEAD --
[[ -f "$old_root/.lake/build/lib/lean/Veir/Parser/LLVM/Importer.olean" &&
   -f "$old_root/.lake/build/lib/lean/Veir/Parser/LLVM/PrintableSource.olean" ]] || {
  echo 'First build Veir.Parser.LLVM.Importer and Veir.Parser.LLVM.PrintableSource in the old checkout.' >&2
  exit 2
}
out="$audit_root/.lake/audit-old"
mkdir -p -- "$out"
cat > "$out/CACHEDIR.TAG" <<'TAG'
Signature: 8a477f597d28d172789f06886806bc55
# Private, regenerable old-version audit objects.
# Regenerate: bash Audit/check-old.sh OLD_CHECKOUT
TAG
common=(Relations RelationFacts Canonical Common CFG Passes ExpansionSource
  ExpansionTiles Expansion Resolver Checker Extraction PublicPrefix CanonicalFacts Range Text RawInput)
modules=()
for name in "${common[@]}"; do modules+=("Audit.CanonicalOrder.$name"); done
modules+=(Audit.OldSide.OldLinks Audit.Axioms Audit.OldSide.Checks)
cd -- "$old_root"
unset LEAN_PATH
for module in "${modules[@]}"; do
  rel=${module//./\/}
  mkdir -p -- "$out/$(dirname -- "$rel")"
  lake env bash -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    exec lean -R "$2" -o "$1/$3.olean" "$2/$3.lean"
  ' old-audit "$out" "$audit_root" "$rel"
done
