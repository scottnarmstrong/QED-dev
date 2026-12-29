#!/bin/bash
# fun.sh PRC : modulo 2^61-PRC: the 283 functions (times 8) and the 87 rows in the integrals left (list f/rows.bin), then the target T/PRC.left as combination of them -> D/PRC/c.txt
export QED_WORK="${QED_WORK:-$PWD}"; cd "$(dirname "$0")"; c=$1; D=D/$c; mkdir -p $D; T="$QED_WORK"/plans/v/target; A=""; for n in $(tail -n +2 idx.txt); do A="$A t/$n.t"; done
if ! grep -q "wrong 0 ; labels left" $D/ser.log 2>/dev/null; then OFF_MEM=8G nice -n 19 "$QED_WORK"/bin/off /usr/bin/time -f "%e s wall %U s cpu %M KB" $T/w/serl2_22_37 $c f/sh.txt $T/one/q17.txt - $D/left $A < f/rows.bin > $D/ser.log 2>&1; tail -n 2 $D/ser.log | cut -c1-200; fi; grep -q "wrong 0 ; labels left" $D/ser.log || exit 1
awk -v D=$D 'NR==FNR{if(FNR>1)id[FNR-2]=$1;next}{print $2 substr($0,length($1)+length($2)+2) > (D "/" id[$1] ".left")}' idx.txt $D/left; for n in $(tail -n +2 idx.txt); do [ -e $D/$n.left ] || : > $D/$n.left; done
[ -s T/$c.left ] || { echo "target not ready"; exit 0; }
cut -d' ' -f2- T/$c.left > $D/1.left; OFF_MEM=4G nice -n 19 "$QED_WORK"/bin/off ./comb478 $D idx.txt $D/c.txt 33 $c > $D/comb.log 2>&1; cat $D/comb.log | cut -c1-400
