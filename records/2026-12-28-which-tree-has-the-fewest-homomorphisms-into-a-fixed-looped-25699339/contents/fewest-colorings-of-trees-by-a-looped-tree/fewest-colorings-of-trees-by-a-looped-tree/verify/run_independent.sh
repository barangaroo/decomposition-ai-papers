#!/bin/sh
# Build outside the source directory. Requires C++17 and the GMP C++ headers.
set -eu
dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/tree-minima.XXXXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM
prefix=${GMP_PREFIX:-/opt/homebrew}
"${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -Werror -isystem "$prefix/include" -L"$prefix/lib" \
  "$dir/independent.cpp" -lgmpxx -lgmp -o "$work/replay"
"$work/replay" "${1:-$dir}"
