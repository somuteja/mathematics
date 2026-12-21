#!/bin/sh
set -eu

lake build
lake env lean Audit.lean

# Export all public theorems with their transitive dependencies, then
# replay them into an empty kernel environment.
set -- $(awk '/^(theorem|lemma) / {print "SigmaPowers." $2}' SigmaPowers/*.lean)
test "$#" -gt 0
echo "Replaying $# public theorems and their dependencies"
out=$(mktemp .lake/proofs.XXXXXXXX)
trap 'rm -f "$out"' EXIT
lake env leanexport SigmaPowers -- "$@" > "$out"
lake check --from-export "$out"
