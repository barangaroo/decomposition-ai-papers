#!/bin/sh
set -eu
cd "$(dirname "$0")"
py="${PYTHON:-python3}"
if [ ! -x "$py" ] && ! command -v "$py" >/dev/null 2>&1; then py=python3; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${GMP_PREFIX:-}" ] && [ -d /opt/homebrew/opt/gmp ]; then
  GMP_PREFIX=/opt/homebrew/opt/gmp
fi

build() {
  if [ -n "${GMP_PREFIX:-}" ]; then
    "${CXX:-c++}" -std=c++17 -O3 -ftrapv -I"$GMP_PREFIX/include" -L"$GMP_PREFIX/lib" "$1.cpp" -lgmpxx -lgmp -o "$tmp/$2"
  else
    "${CXX:-c++}" -std=c++17 -O3 -ftrapv "$1.cpp" -lgmpxx -lgmp -o "$tmp/$2"
  fi
}

for name in centroid center; do
  build "$name" "$name"
  "$tmp/$name" "$@" >"$tmp/$name.values"
done
"$py" -B compare.py "$tmp/centroid.values" "$tmp/center.values" "$@"
[ "${1:-}" = --base ] && exit 0

"$py" -B mesh.py
"$py" -B tiles.py
for name in interval recheck; do
  build "../finite/$name" "$name"
  "$tmp/$name" <boxes.txt
done
build ../variance/check check
"$py" -Bu root_check.py "$tmp/check"
build ../variance/second second
"$py" -Bu root_raw.py "$tmp/second"
