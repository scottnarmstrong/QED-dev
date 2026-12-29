#!/bin/bash
# step9.sh: repair of the rows 900001..900006 of w/P.poly -> w/P2.poly
. "$(dirname "$(readlink -f "$0")")/env.sh"; export ALLOWED=w/gen.allowed
$PY src/hidrows.py split; i=0; A=""; for m in 101 211 307 401 503 601; do i=$((i+1)); MEM=5G; MVAL=$m off ./dump w/hM.map w/hid.U w/hs.d w/hs$i 1 0 0 $dpt 4 > log/dumphs.$i.log 2>&1; A="$A $m w/hs$i"; done
off ./polysys w/hs.poly $A > log/polysyshs.log 2>&1; cat log/polysyshs.log; mv w/hs1.lab w/hs.lab; mv w/hs1.rows w/hs.rows; for i in 1 2 3 4 5 6; do for e in sys req bas rows lab; do rm -f -- w/hs$i.$e; done; done
off $PY src/hidrows.py merge; sha256sum w/P2.poly; say "step 9 done"
