#!/bin/sh
# usage: QED_ROOT=/path/to/checkout sh run.sh [OUTDIR]     (branch he6; read only)   PYTHON, CXX, JOBS optional
set -eu
: "${QED_ROOT:?set QED_ROOT to a checkout of QED-dev, branch he6}"
here=$(cd "$(dirname "$0")" && pwd); QED_ROOT=$(cd "$QED_ROOT" && pwd); export QED_ROOT here
out=${1:-$here/new}; mkdir -p "$out"; out=$(cd "$out" && pwd); export out
PY=${PYTHON:-python3}; case $PY in */*) PY=$(cd "$(dirname "$PY")" && pwd)/$(basename "$PY");; esac; export PY
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
cd "$here/f3h"; ${CXX:-g++} -O2 -o sym2 sym2.cpp
"$PY" base.py > "$out/f3h_base.out"; "$PY" ins.py > "$out/f3h_ins.out"
xargs -P "${JOBS:-4}" -I{} sh -c 'set -- {}; o=$1; d=$2; shift 2; cd "$here/$d" && "$PY" "$@" > "$out/$o.out" || { echo "FAILED: $o"; exit 1; }' <<'L'
f3h_forest f3h forest.py
f3h_terms f3h terms.py
b obl b.py
g obl g.py
h obl h.py
i obl i.py
j obl j.py
two obl two.py
delta obl delta.py
soft_a obl soft_all.py a
soft_b obl soft_all.py b
soft_c obl soft_all.py c
soft_d obl soft_all.py d
soft_g obl soft_all.py g
soft_h obl soft_all.py h
soft_i obl soft_all.py i
soft_j obl soft_all.py j
ccoef3_j_1 obl ccoef3.py j 12 5 1
ccoef3_j_2 obl ccoef3.py j 12 5 2
ccoef3_j_3 obl ccoef3.py j 12 5 3
ccoef3_i_1 obl ccoef3.py i 16 7 1
ccoef3_i_2 obl ccoef3.py i 16 7 2
ctest_j_4 obl ctest.py j 60 4
ctest_j_43 obl ctest.py j 60 4.3
ctest_i_4 obl ctest.py i 40 4
L
cd "$here/obl"; for f in j:12:5 i:16:7; do IFS=:; set -- $f; unset IFS; CTL=1 "$PY" ccoef3.py $1 $2 $3 > "$out/ccoef3_$1_control.out"; done
echo done
