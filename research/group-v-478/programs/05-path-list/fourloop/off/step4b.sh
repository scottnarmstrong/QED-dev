#!/bin/bash
# step4b.sh: functions of w/Bt1.ix (few lines first; function 211 of set1w in addition as line 885) and derivatives in M (ids 500000+i): relations w/d1.U, values, coordinates in w/Btri.ix (exch31, complete start basis)
. "$(dirname "$(readlink -f "$0")")/env.sh"; Q=${Q:-65521}; export ALLOWED=w/gen.allowed MVAL=$M; n=d1
$PY src/deriv.py w/Bt1.ix w/$n.d; $PY src/rnd.py w/$n.d w/$n.r.d; sed 's/^[0-9]*/1/' w/hid.d >> w/$n.r.d; (run $n w/gen.allowed; export PTS=a.pt SMIN=1 TUNE=2 TELL=1; off ../../joint ../hM.map ../$n.rel $NT $R ../$n.r.d) > log/$n.log 2>&1 || say FAILED $n
grep -v Status log/$n.log | tail -2; grep Status log/$n.log | awk '{m[$2]=$17} END{for(s in m)if(m[s]>0)print "missing",s,m[s]}' | head; (grep '^U' w/$n.rel; cat w/hid.U) > w/$n.U; rm -f -- w/$n.rel w/$n.r.d; say "relations $n $(grep -c '^U' w/$n.U)"
off ./qred31 w/hM.map w/$n.U w/$n.d w/$n.b31 $NT $Q 120 1 4 > log/$n.b31.log 2>&1; grep "^targets\|WARN\|wall\|not in" log/$n.b31.log | cut -c1-220; say values
off ./exch31 $Q 120 w/Btri.ix w/$n.res $NT w/$n.b31 > log/exch1.log 2>&1; cat log/exch1.log; say "step 4b done"
