#!/usr/bin/env bash
# Run from a fresh clone. No prebuilt project oleans are supplied.
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != "--env" ]]; then
  if [[ ! -f lake-manifest.json ]]; then lake update; fi
  lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex \
    Mathlib.Analysis.SpecialFunctions.Complex.Circle \
    Mathlib.RingTheory.Polynomial.Cyclotomic.Roots \
    Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots Mathlib.Data.ZMod.Basic \
    Mathlib.Tactic Mathlib.Data.Set.Card Mathlib.Topology.Connected.Basic
  exec lake env bash ./check.sh --env
fi
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean --version | grep -q 'version 4.33.1,'
modules=(Rays Basics Hits Core Classify Counts Numbers Union Arc Fibres Vertices Assembly Slice0 Slice1 Slice2 Slice3 Slice4 Tables A338422)
# All proofs are checked by the ordinary Lean kernel. Keep memory usage predictable.
for m in "${modules[@]}"; do
  printf '\nBuilding %s\n' "$m"
  lean -j"${LEAN_THREADS:-2}" -o "$m.olean" "$m.lean"
done
lean Example.lean
echo 'Checking the axiom dependencies of the result'
lean Audit.lean
echo 'PASS: Square.A338422'
