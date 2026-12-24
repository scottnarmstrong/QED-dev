#!/bin/zsh
cd ${0:h}; for d in 4 987654321; do for x in h c d f j a i g b e; do echo "$x $d scan"; done; done > jobs.txt
for x in h c d f j a i g b e; do echo "$x 4 list"; done >> jobs.txt
for d in 4 987654321; do for x in h c d f j a i g b e; do echo "$x $d ctrl"; done; done >> jobs.txt
xargs -P4 -L1 sh -c 'python3 marg.py $0 $1 $2 > log/$2_$0_$1.txt 2> log/$2_$0_$1.err' < jobs.txt; echo alldone > log/ALLDONE
