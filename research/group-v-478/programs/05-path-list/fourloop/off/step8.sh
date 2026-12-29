#!/bin/bash
# step8.sh: the system of the final list ../basis/path884.ix: functions, derivatives in M (ids 500000+i, i = line of path884.ix from 0) and the six relations between sectors (ids 900001..900006) -> relations w/P.U, polynomials in h and M: w/P.poly, P.lab, P.rows
. "$(dirname "$(readlink -f "$0")")/env.sh"; export ALLOWED=w/gen.allowed MVAL=$M; n=P
$PY src/deriv.py ../basis/path884.ix w/$n.d; awk '!($1 in k){k[$1]=900001+c++} {$1=k[$1]; print}' w/hid.d >> w/$n.d; awk '$1>900000{print $1}' w/$n.d | sort -u | wc -l
$PY src/rnd.py w/$n.d w/$n.r.d; (run $n w/gen.allowed; export PTS=a.pt SMIN=1 TUNE=2 TELL=1; off ../../joint ../hM.map ../$n.rel $NT $R ../$n.r.d) > log/$n.log 2>&1 || say FAILED $n
grep -v Status log/$n.log | tail -2; grep Status log/$n.log | awk '{m[$2]=$17} END{for(s in m)if(m[s]>0)print "missing",s,m[s]}' | head; (grep '^U' w/$n.rel; cat w/hid.U) > w/$n.U; say "relations $n $(grep -c '^U' w/$n.U)"
i=0; A=""; for m in 101 211 307 401 503 601; do i=$((i+1)); MEM=5G; MVAL=$m off ./dump w/hM.map w/$n.U w/$n.d w/P$i 1 0 0 $dpt 4 > log/dumpP.$i.log 2>&1 & A="$A $m w/P$i"; done; wait; MEM=30G; off ./polysys w/P.poly.t $A > log/polysysP.log 2>&1; tail -2 log/polysysP.log; mv w/P1.lab w/P.lab; mv w/P1.rows w/P.rows; mv w/P.poly.t w/P.poly
for i in 1 2 3 4 5 6; do for e in sys req bas rows lab; do rm -f -- w/P$i.$e; done; done; ls -la w/P.poly w/P.lab w/P.rows; sha256sum w/P.poly w/P.lab w/P.rows; say "step 8 done"
