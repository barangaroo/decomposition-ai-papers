#!/bin/sh
set -eu
cd "$(dirname "$0")"
py="${PYTHON:-python3}"
"$py" -B cover.py
"$py" -B area.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${GMP_PREFIX:-}" ] && [ -d /opt/homebrew/opt/gmp ]; then
  GMP_PREFIX=/opt/homebrew/opt/gmp
fi
for name in interval recheck; do
  if [ -n "${GMP_PREFIX:-}" ]; then
    "${CXX:-c++}" -std=c++17 -O3 -ftrapv -I"$GMP_PREFIX/include" -L"$GMP_PREFIX/lib" "$name.cpp" -lgmpxx -lgmp -o "$tmp/$name"
  else
    "${CXX:-c++}" -std=c++17 -O3 -ftrapv "$name.cpp" -lgmpxx -lgmp -o "$tmp/$name"
  fi
  "$tmp/$name" <boxes.txt
done
