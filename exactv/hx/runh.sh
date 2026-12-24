#!/bin/zsh
cd ${0:h}
print -l "all true 0/4" "all true 1/4" "all true 2/4" "all true 3/4" | xargs -P4 -L1 sh -c 'INS=$1 python3 hray.py x $0 $2 > log/h_$0_$1_$(echo $2|tr / _).txt 2>&1'
echo done > log/H_ALL_DONE
