#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/NestedVerification"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for file in NestedCutoffs NestedVerification/{Renewal,Raw,Order,ModelProof,Counts,Policy,Priors,Tenth,Marks,Histories,Limit} NestedVerification;do
  echo "Checking $file.lean"
  lean -o "$out/$file.olean" "$file.lean"
done
echo "All modules passed."
