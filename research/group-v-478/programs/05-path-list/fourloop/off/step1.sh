#!/bin/bash
# step1.sh: usual integrals of every sector of w/secs3.txt (w/gen.allowed) and the hidden relations between sectors (w/hid.U, w/hid.d)
. "$(dirname "$(readlink -f "$0")")/env.sh"
[ -s w/hM.map ] || $PY src/mkmap.py M w/hM.map; [ -s w/hz.map ] || $PY src/mkmap.py $M w/hz.map
$PY src/simple.py w/simp.d 1 1 1; (run s w/none.allowed; export PTS=a.pt SMIN=1 TUNE=0; off ../../joint ../hz.map ../simp.out $NT $R ../simp.d) > log/simp.log 2>&1; tail -1 log/simp.log; $PY src/mast.py w/simp.out v w/gen.allowed; awk '{n+=$2} END {print "usual integrals",n}' w/gen.allowed; say integrals
(run d w/gen.allowed; export DEP=1,1,2,3 LO=4 PTS=a.pt SMIN=1; off ../../dep ../hz.map ../dep.d $NT $R none.d) > log/dep.log 2>&1; tail -1 log/dep.log
rel1(){ $PY src/rnd.py w/$1.d w/$1.r.d; (run d w/gen.allowed; export PTS=a.pt SMIN=1 TUNE=2 TELL=1; off ../../joint ../hz.map ../$1.rel $NT $R ../$1.r.d) > log/$1.rel.log 2>&1; grep -v Status log/$1.rel.log | tail -2; ALLOWED=w/gen.allowed MVAL=$M off ./qredp w/hz.map w/$1.rel w/$1.d w/$1.bin $NT 0 0 $dpt 4 > log/$1.val.log 2>&1; grep "^targets\|WARN" log/$1.val.log | tail -2; }
rel1 dep; $PY src/hid.py w/dep.bin > log/hid.log; cut -c1-160 log/hid.log; S=$(awk '/^new relation/ {printf "%s%d",(n++?",":""),$5*4096+$6}' log/hid.log); say "sectors with hidden relations $S"
if [ -z "$S" ]; then : > w/hid.U; : > w/hid.d; else (run d w/gen.allowed; export SINGLE=$S DEP=1,1,2,40 LO=4 PTS=a.pt SMIN=1; off ../../dep ../hz.map ../ds.d $NT $R none.d) > log/ds.log 2>&1; rel1 ds; $PY src/pick.py; fi; wc -l w/hid.U w/hid.d; say "step 1 done"
