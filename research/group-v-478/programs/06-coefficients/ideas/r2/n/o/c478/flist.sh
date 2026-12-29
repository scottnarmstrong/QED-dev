#!/bin/bash
# flist.sh : list of relations that reduces the 283 functions and the 87 rows (f_all.d), one thread; settings of target/sixsets/run.sh, places ball.map -> F.out
cd "$(dirname "$0")/.."; T=../../../../target/w; export TD=0 MINT=4 SMIN=1 TIE=6 TW=2 TV=2 TK=0 TL=1 TM=1 PRC=1 COUNTS=$T/ball.cnt ALLOWED=$T/allowed.txt NOTAN=1; unset PREFER
OFF_MEM=6G nice -n 19 ../../../../../../bin/off /usr/bin/time -f "%e s wall %U s cpu %M KB" ./opt $T/ball.map c478/F.out 1 137814509545314243 1 -1,0,-1,1,1,1,0,1 c478/f_all.d > c478/F.log 2> c478/F.st; echo done >> c478/F.st
