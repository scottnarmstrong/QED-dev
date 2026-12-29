#!/bin/bash
# step4c.sh: as the last line of step4b.sh, with all six relations between sectors (w/hid6.b31 from w/c0.b31; the list w/d1.U alone gives only three, because no label of w/d1.d lies in the sectors 7:2035 and 12:1471)
. "$(dirname "$(readlink -f "$0")")/env.sh"; Q=${Q:-65521}
off ./exch31 $Q 120 w/Btri.ix w/d1.res $NT w/hid6.b31 w/d1.b31 > log/exch1.log 2>&1; cat log/exch1.log; say "step 4c done"
