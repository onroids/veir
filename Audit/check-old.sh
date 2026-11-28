#!/usr/bin/env bash
# Compile the old identities with the old provider, never with new-version objects.
set -euo pipefail

if [[ $# != 1 ]]; then
  echo 'Usage: bash Audit/check-old.sh OLD_CHECKOUT' >&2
  exit 2
fi
audit_root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
old_root=$(cd -- "$1" && pwd -P)
old_commit=58be3476799b6b41d6dbc36e7fdfd0e252297459
[[ $(git -C "$old_root" rev-parse HEAD) == "$old_commit" ]]
git -C "$old_root" diff --quiet HEAD --
[[ -f "$old_root/.lake/build/lib/lean/Veir/Parser/LLVM/Importer.olean" ]] || {
  echo 'First build Veir.Parser.LLVM.Importer in the old checkout.' >&2
  exit 2
}
out="$audit_root/.lake/audit-old"
mkdir -p -- "$out"
cat > "$out/CACHEDIR.TAG" <<'TAG'
Signature: 8a477f597d28d172789f06886806bc55
# Private, regenerable old-version audit objects.
# Regenerate: bash Audit/check-old.sh OLD_CHECKOUT
TAG
modules=(
  Audit.CanonicalMigration.OldResolver
  Audit.CanonicalMigration.OldValidator
  Audit.OldSide.ExtractionAudit
  Audit.CanonicalMigration.OldFrontend
  Audit.CanonicalMigration.PublicPrefix
  Audit.OldSide.OldPublicComparison
  Audit.CanonicalSource.RawExpansion
  Audit.Axioms
  Audit.OldSide.Checks
)
cd -- "$old_root"
# Do not inherit a caller's audit or new-version object search path.
unset LEAN_PATH
for module in "${modules[@]}"; do
  rel=${module//./\/}
  mkdir -p -- "$out/$(dirname -- "$rel")"
  lake env bash -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    exec lean -R "$2" -o "$1/$3.olean" "$2/$3.lean"
  ' old-audit "$out" "$audit_root" "$rel"
done
