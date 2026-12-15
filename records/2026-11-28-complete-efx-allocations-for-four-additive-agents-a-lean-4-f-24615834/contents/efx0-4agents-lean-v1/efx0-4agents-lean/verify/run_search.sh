#!/usr/bin/env bash
# Rerun the seeded m = 10 search (16 threads; about 34 s on an Apple M5 Max).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PKG="$(dirname "$HERE")"
CXX="${CXX:-c++}"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
"$CXX" -std=c++20 -O3 -pthread "$PKG/search/m10_frontier_campaign.cpp" -o "$WORK/m10"
"$WORK/m10"
