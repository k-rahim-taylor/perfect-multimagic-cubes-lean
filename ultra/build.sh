#!/bin/bash
# Build the UltraFunnyUnifiedMultiMagic package module by module with this repository's Lean + Mathlib project.
# From the repository root:  lake exe cache get   (Mathlib oleans, once)   then   bash ultra/build.sh
# Each module is compiled to ultra/.olean; #print axioms lines appear in ultra/logs/.
set -u
cd "$(dirname "$0")/.." || exit 1
O=ultra/.olean; L=ultra/logs; mkdir -p "$O" "$L"
MODS="Ultra.Defs Ultra.Core Ultra.T128 Ultra.T256 Ultra.T512 Ultra.T1024 Ultra.Product Ultra.TetraDefs
Ultra.TetraBase Ultra.TetraWitness2048 Ultra.TetraWitness4096 Ultra.Tetra2048 Ultra.Tetra4096
Ultra.PowEngine Ultra.PowCube Ultra.T2048 Ultra.T8192 Ultra.T64 Ultra.Hexprism Ultra.Unified Ultra.Orders UltraFunnyUnifiedMultiMagic"
for M in $MODS; do
  F=ultra/${M//.//}.lean; B=$O/${M//.//}; mkdir -p "$(dirname "$B")"
  echo "== $M"
  lake env bash -c "LEAN_PATH=\$LEAN_PATH:$O lean -R ultra -o $B.olean -i $B.ilean $F" > "$L/$M.out" 2>&1 || { echo "FAILED: $M (see $L/$M.out)"; exit 1; }
  grep "depends on axioms" "$L/$M.out" || true
done
echo "== all modules built"
