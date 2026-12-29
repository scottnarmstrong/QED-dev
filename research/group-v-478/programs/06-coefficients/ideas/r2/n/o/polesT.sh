#!/bin/bash
# polesT.sh TAG : one target of the 478 (d12456.d): replay with live_m, rows and certificate, order of the elimination, one prime with 22 orders -17..4 (programs and target file of target/ read only) -> x_TAG
export QED_WORK="${QED_WORK:-$PWD}"; cd "$(dirname "$0")"; T="$QED_WORK"/plans/v/target; BO="$QED_WORK"/bin/off; mkdir -p x_$1/Y
grep '^U' $1.out | awk '{if($4>=1048576)$4-=1048576; print}' > $1.U; export PRC=1 SMIN=1; unset PREFER; [ -s $1.pref ] && { sort -u $1.pref > $1.prf; export PREFER=$1.prf; }
OFF_MEM=16G nice -n 19 $BO env ROWS=x_$1/rows.bin LAYER=99 LFILE=x_$1/certificate.txt TD=0 /usr/bin/time -f "%e s wall %U s cpu %M KB" ./live_m $T/w/ball.map $1.seq 12 137814509545314243 1 0,0,0,1,1,1,0,1 $T/w/d12456.d $1.U 1 0 > $1.llog 2>&1; rm -f $1.seq.bin; tail -1 $1.llog; grep "^after lines 4" $1.llog | cut -c1-200
cd x_$1; OFF_MEM=10G nice -n 19 $BO $T/w/sched 80 sh.txt < rows.bin > sched.log; tail -1 sched.log | cut -c1-300
OFF_MEM=12G nice -n 19 $BO /usr/bin/time -f "%e s wall %U s cpu %M KB" $T/w/serl2_22_37 1 sh.txt $T/one/q17.txt Y/1.part Y/1.left $T/one/tgt.t < rows.bin > Y/1.log 2>&1; tail -2 Y/1.log | cut -c1-300
