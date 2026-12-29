#!/bin/bash
# step2.sh: convergent labels (z < 1) and their relations. FR = share of the labels u.v with one more dot (default 1/6 as in set 3)
. "$(dirname "$(readlink -f "$0")")/env.sh"
$PY prep.py $LIST || exit 1; $PY src/offcand.py w/c0.d 0 100000 0CQ | cut -c1-600; $PY src/offcand.py w/z2.d 1 300000 0 | cut -c1-300; $PY src/offcand.py w/c1.d 1 1000000 0C | cut -c1-300; $PY comb.py ${FR:-0.1667}
for n in pref c0 c2; do $PY src/rnd.py w/$n.d w/$n.r.d; sed 's/^[0-9]*/1/' w/hid.d >> w/$n.r.d; (run $n w/gen.allowed; export PTS=a.pt SMIN=1 TUNE=2 TELL=1; off ../../joint ../hM.map ../$n.rel $NT $R ../$n.r.d) > log/$n.log 2>&1 || say FAILED $n; grep -v Status log/$n.log | tail -2; grep Status log/$n.log | awk '{m[$2]=$17} END{for(s in m)if(m[s]>0)print "missing",s,m[s]}' | head; (grep '^U' w/$n.rel; cat w/hid.U) > w/$n.U; rm -f -- w/$n.rel w/$n.r.d; say "relations $n $(grep -c '^U' w/$n.U)"; done
