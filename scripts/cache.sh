#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Mathlib's cache client includes the transitive closure of these imports.
mapfile -t modules < <(
  awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}
       $1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' \
    Challenge.lean Solution.lean ConnectedDS.lean ConnectedDS/*.lean |
  LC_ALL=C sort -u
)
if (( ${#modules[@]} == 0 )); then
  echo "No Mathlib imports found" >&2
  exit 1
fi
lake exe cache get "${modules[@]}"
