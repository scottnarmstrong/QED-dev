#!/bin/bash
# pass2.sh = pass1.sh with saved state (OUT.state after every layer; RESUME=1 continues)
# pass1.sh IN.d OUT THREADS TUNE STOPAT [OPTS]: relations used for the targets in IN.d, modulo 2^61-1 at d=137814509545314243
export QED_WORK="${QED_WORK:-$PWD}"; cd "$QED_WORK"/plans/v/fourloop/w; PTS=a.pt RESUME=$RESUME SMIN=${SMIN:-1} TUNE=$4 STOPAT=$5 TELL=1 STATE=$2.state ../run ../joint_ck2 hosts.map $2 $3 0 0 ${6:-0,0,0,1,1,1,0,1} $1 >> $2.log 2>&1; rc=$?; [ $rc = 0 ] && grep -q '^TOTAL' $2.log || { echo "RELATION SEARCH FAILED rc=$rc, $2 is incomplete"; mv $2 $2.incomplete; exit 1; }; tail -3 $2.log; grep '^Status' $2.log | awk '{if($17>0)m[$2]=$17; else delete m[$2]} END{for(s in m)print "missing at sector",s,m[s]}' | sort | head -20
