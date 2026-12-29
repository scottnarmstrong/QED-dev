#!/bin/bash
# step11.sh: second reference, continued: the six relations exactly at M = 97/59, q = 65519 (w/hidx.d), then the coordinates in ../basis/path884.ix -> w/R.res, w/Aref2.npy
. "$(dirname "$(readlink -f "$0")")/env.sh"; export ALLOWED=w/gen.allowed MVAL=97/59; Q=65519
off ./qred31 w/hM.map w/P.U w/hidx.d w/Rx.b31 $NT $Q 120 1 4 > log/Rx.b31.log 2>&1; grep "^targets\|WARN\|wall\|not in\|relation between" log/Rx.b31.log | cut -c1-220
$PY src/hidas.py w/Rx.b31 w/Rh6.b31 w/Rh.b31 || exit 1; say relations
