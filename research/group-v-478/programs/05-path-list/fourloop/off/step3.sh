#!/bin/bash
# step3.sh: values with h = (d-4)/2 = q (q-adic), M = 83/71, prime Q (default 65521), 120 digits; start basis from 60 digits; exchange; choice with the 283 first. A finished file is not made again (delete it by name to repeat)
. "$(dirname "$(readlink -f "$0")")/env.sh"; Q=${Q:-65521}; export ALLOWED=w/gen.allowed MVAL=$M
val(){ [ -s w/$1.b$2 ] || { off ./qred$2 w/hM.map w/$1.U w/$1.d w/$1.t$2 $NT $Q $3 1 4 > log/$1.b$2.log 2>&1 && mv w/$1.t$2 w/$1.b$2; }; grep "^targets\|WARN\|wall\|not in" log/$1.b$2.log | cut -c1-220; }
val c0 16 60; [ -s w/c0.ch ] || { NT=$NT VERB=1 OUT=w/c0.ch off ./latt16v w/c0.b16 $Q 60 4 0 2>&1 | tail -12 | cut -c1-300; }; say start
for n in pref c0 c2; do val $n 31 120; done; say values
[ -s w/all.res ] || { off ./exch31 $Q 120 w/c0.ch w/all.tmp $NT w/c0.b31 w/c2.b31 w/pref.b31 > log/exch.log 2>&1 && mv w/all.tmp w/all.res; }; tail -4 log/exch.log; $PY choose1.py w/all.res $Q w/Bnew.ix w/pref.d.ix w/c0.d.ix w/c2.d.ix; say done
