#!/bin/bash
# start.sh M.pkl GROWTH [FIRST LAST] : first part of the numerical steps for the row of all 478 diagrams (needs only the matrix and the growth file). Tests the input, then num/run.py; what exists is skipped.
export QED_WORK="${QED_WORK:-$PWD}"; set -e; H="$QED_WORK"; N=$H/plans/v/chain/num478; cd $N; test ! -e w/growth.txt || cmp "$2" w/growth.txt
cp "$2" w/growth.txt; ln -sfn "$(realpath "$1")" w/M.pkl
python3 -I - <<'P'
L=[l.split() for l in open('w/B1.ix')]; G=[l.split() for l in open('w/growth.txt') if l[0]!='#']; assert len(L)==len(G)==857,(len(L),len(G)); bad=[(i,a[0],b[3]) for i,(a,b) in enumerate(zip(L,G)) if a[0]!=b[3]]; assert not bad,bad[:5]; print('growth file: order of the functions right; smallest and largest order',min(int(g[0]) for g in G),max(int(g[0]) for g in G))
P
sha256sum w/M.pkl w/growth.txt w/B1.ix w/coefv.pkl w/link123.txt > log/INPUT.txt; STEPS=first_steps exec python3 $H/plans/v/chain/num/run.py $H/plans/v/chain/sets/all478.json $3 $4
