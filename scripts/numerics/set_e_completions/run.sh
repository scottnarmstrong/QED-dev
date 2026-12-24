# usage: QED_ROOT=... PY=python3 sh run.sh FAMINDEX...   evaluates the traces (11 processes, 110 points each)
cd "$(dirname "$0")"; mkdir -p raw; [ -x trace ] || g++ -O3 -march=native -std=c++17 -o trace trace.cpp
for f in "$@"; do ${PY:-python3} -c "
from common import *
print(*[x for part in kin($f) for y in part for x in (y if isinstance(y,list) else [y])])" > raw/kin$f
for s in 1 2 3 4 5 6 7 8 9 10 11; do ./trace $f $s 110 < raw/kin$f > raw/f$f.$s & done; wait; done
