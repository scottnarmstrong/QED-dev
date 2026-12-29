#!/bin/bash
# one.sh PRC : the one target of the 478 (d12456.d as series one/tgt.t, old list one/rows.bin with order sh80.txt) modulo 2^61-PRC: coefficients of the 295 integrals left, 37 orders from (d-4)^-17 -> T/PRC.left ; multipliers are not written
export QED_WORK="${QED_WORK:-$PWD}"; cd "$(dirname "$0")"; T="$QED_WORK"/plans/v/target; OFF_MEM=8G nice -n 19 "$QED_WORK"/bin/off /usr/bin/time -f "%e s wall %U s cpu %M KB" $T/w/serl2_22_37 $1 $T/one/sh80.txt $T/one/q17.txt - T/$1.part $T/one/tgt.t < $T/one/rows.bin > T/$1.log 2>&1
grep -q "wrong 0 ; labels left 295 " T/$1.log && mv T/$1.part T/$1.left; tail -n 2 T/$1.log | cut -c1-300
