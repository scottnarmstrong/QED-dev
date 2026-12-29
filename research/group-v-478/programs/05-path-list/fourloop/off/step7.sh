#!/bin/bash
# step7.sh: the seven new functions of w/Btri4.ix and their derivatives in M (ids 600000+i): relations w/d7.U, values, coordinates in w/Btri.ix -> w/d7.res; the other derivatives are known from w/d1.res
. "$(dirname "$(readlink -f "$0")")/env.sh"; Q=${Q:-65521}; export ALLOWED=w/gen.allowed MVAL=$M; n=d7
awk 'NR==FNR{b[$1]=1;next} !($1 in b)' w/Btri.ix w/Btri4.ix > w/new7.ix; wc -l w/new7.ix
$PY src/deriv.py w/new7.ix w/$n.0.d; awk '{if($1>=500000&&$1<500100)$1=$1+100000; print}' w/$n.0.d > w/$n.d; $PY src/rnd.py w/$n.d w/$n.r.d; sed 's/^[0-9]*/1/' w/hid.d >> w/$n.r.d; (run $n w/gen.allowed; export PTS=a.pt SMIN=1 TUNE=2 TELL=1; off ../../joint ../hM.map ../$n.rel $NT $R ../$n.r.d) > log/$n.log 2>&1 || say FAILED $n
grep -v Status log/$n.log | tail -2; grep Status log/$n.log | awk '{m[$2]=$17} END{for(s in m)if(m[s]>0)print "missing",s,m[s]}' | head; (grep '^U' w/$n.rel; cat w/hid.U) > w/$n.U; say "relations $n $(grep -c '^U' w/$n.U)"
off ./qred31 w/hM.map w/$n.U w/$n.d w/$n.b31 $NT $Q 120 1 4 > log/$n.b31.log 2>&1; grep "^targets\|WARN\|wall\|not in" log/$n.b31.log | cut -c1-220; say values
off ./exch31 $Q 120 w/Btri.ix w/$n.res $NT w/hid6.b31 w/d1.b31 w/$n.b31 > log/exch7.log 2>&1; cat log/exch7.log; say "step 7 done"
