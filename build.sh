#!/bin/sh
# Compile the C++ order engines into margins/ and residual/ (needs a C++17 compiler).
set -e
cd "$(dirname "$0")"
if [ "$(uname)" = Darwin ]; then
  K=$(xcrun --show-sdk-path); F="-isysroot $K -I$K/usr/include/c++/v1"
fi
for e in eng eng2 eng3 engc engl; do
  ${CXX:-c++} $F -O3 -march=native -std=c++17 -o margins/$e margins/$e.cpp
  cp margins/$e residual/$e
done
