#!/bin/bash
# run.sh TAG MAP COUNTS TARGET THREADS : the optimizer with the settings of target/sixsets/run.sh; other settings from the environment (TD, NOTAN=, TSTD, TR, TN, TLATE, TW, TV, TK, TL, TM, O, WINS)
cd "$(dirname "$0")"; T=../../../../target/w; export TD=${TD:-0} MINT=${MINT:-4} SMIN=1 TIE=${TIE:-6} TW=${TW:-2} TV=${TV:-2} TK=${TK:-0} TL=${TL:-1} TM=${TM:-1} PRC=1 COUNTS=$T/$3 ALLOWED=$T/allowed.txt; [ -n "$TAN" ] || export NOTAN=1; unset PREFER
OFF_MEM=${MEM:-12G} nice -n 19 ../../../../../../bin/off /usr/bin/time -f "%e s wall %U s cpu %M KB" ./${B:-opt} $T/$2 $1.out $5 137814509545314243 1 ${O:--1,0,-1,1,1,1,0,1} $T/$4 > $1.log 2> $1.st; tail -1 $1.st; tail -1 $1.log
