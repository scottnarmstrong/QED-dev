#!/bin/sh
# Compile the repaired series engine (needs a C++17 compiler).
set -e
cd "$(dirname "$0")"
if [ "$(uname)" = Darwin ]; then
  K=$(xcrun --show-sdk-path); F="-isysroot $K -I$K/usr/include/c++/v1"
fi
${CXX:-c++} $F -O3 -march=native -std=c++17 -o eng4 eng4.cpp
${CXX:-c++} $F -O3 -march=native -std=c++17 -o sym2 sym2.cpp
